/-
Jeromie Beasley. Released under the MIT licence (file LICENSE).
-/
module

public import HiddenState.Density
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# What a present observation can forget

When does the visible present decide the visible future? For a linear update there is an exact test,
and finitely many steps settle it. For a finite quantum system the answer is: exactly when the
matrix `H` has no coupling between the visible part and the environment.
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace MeasureTheory

section Linear
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Two present states have the same visible future exactly when the first `dim Y` visible readings
agree. -/
theorem same_future_iff [FiniteDimensional K Y] (C : Y →ₗ[K] X) (A : Module.End K Y) (x y : Y) :
    (∀ k, C ((A ^ k) x) = C ((A ^ k) y)) ↔
      ∀ k < Module.finrank K Y, C ((A ^ k) x) = C ((A ^ k) y) := by
  have h := source_eq_zero_iff_lt_finrank C A (x - y)
  simpa only [map_sub, sub_eq_zero] using h

/-- The present reading alone decides every later reading exactly when the update sends invisible
states to invisible states. -/
theorem present_suffices_iff (C : Y →ₗ[K] X) (A : Module.End K Y) :
    (∀ x y, C x = C y → ∀ k, C ((A ^ k) x) = C ((A ^ k) y)) ↔ ∀ v, C v = 0 → C (A v) = 0 := by
  constructor
  · intro h v hv
    simpa using h v 0 (by rw [hv, map_zero]) 1
  · intro h x y hxy k
    have key : ∀ k, C ((A ^ k) (x - y)) = 0 := by
      intro k
      induction k with
      | zero => simp [hxy]
      | succ k ih => rw [pow_succ']; exact h _ ih
    have := key k
    rwa [map_sub, map_sub, sub_eq_zero] at this

/-- The count `dim Y` cannot be lowered: in a chain of `d + 1` places moving one place per step, the
last place is unseen for `d` readings and then seen. -/
theorem chain_sharp (d : ℕ) :
    ∃ (C : (ℕ → K) →ₗ[K] K) (A : Module.End K (ℕ → K)) (v : ℕ → K),
      (∀ k < d, C ((A ^ k) v) = 0) ∧ C ((A ^ d) v) = 1 ∧ ∀ i, d < i → v i = 0 := by
  let A : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ
  have hA (k : ℕ) (w : ℕ → K) (i : ℕ) : (A ^ k) w i = w (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (A ^ k) w (i + 1) = _
      rw [ih]; congr 1; omega
  refine ⟨LinearMap.proj 0, A, Pi.single d 1, fun k hk ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [LinearMap.proj_apply, hA]; exact Pi.single_eq_of_ne (by omega) _
  · rw [LinearMap.proj_apply, hA]; simp
  · exact Pi.single_eq_of_ne (by omega) _
end Linear

section Coupling
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m n : Type*} [Fintype m] [Fintype n]

theorem traceEnv_apply (A : Matrix (m × n) (m × n) ℂ) (i j : m) :
    traceEnv A i j = ∑ k, A (i, k) (j, k) := rfl

theorem trace_traceEnv (A : Matrix (m × n) (m × n) ℂ) : (traceEnv A).trace = A.trace := by
  simp [Matrix.trace, traceEnv_apply, Fintype.sum_prod_type]

theorem traceEnv_conjTranspose (A : Matrix (m × n) (m × n) ℂ) :
    traceEnv Aᴴ = (traceEnv A)ᴴ := by
  ext i j; simp [traceEnv_apply]

theorem liouvillian_apply (H A : Matrix (m × n) (m × n) ℂ) :
    liouvillian H A = -Complex.I • (H * A - A * H) := rfl

/-- The rate of change of the visible marginal along an evolution. -/
theorem hasDerivAt_traceEnv {H : Matrix (m × n) (m × n) ℂ} {ρ : ℝ → Matrix (m × n) (m × n) ℂ}
    (hρ : ∀ t, HasDerivAt ρ (liouvillian H (ρ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ traceEnv (ρ s)) (traceEnv (liouvillian H (ρ t))) t :=
  (realCLM (traceEnv (m := m) (n := n))).hasFDerivAt.comp_hasDerivAt t (hρ t)

variable [DecidableEq m] [DecidableEq n]

/-- Without coupling, the visible rate of change depends on the visible marginal only. -/
theorem traceEnv_liouvillian_uncoupled (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (v : Matrix (m × n) (m × n) ℂ) :
    traceEnv (liouvillian (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) v) =
      -Complex.I • (A * traceEnv v - traceEnv v * A) := by
  have h1 : traceEnv ((A ⊗ₖ (1 : Matrix n n ℂ)) * v) = A * traceEnv v := by
    ext i j
    simp only [traceEnv_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : traceEnv (v * (A ⊗ₖ (1 : Matrix n n ℂ))) = traceEnv v * A := by
    ext i j
    simp only [traceEnv_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    exact Finset.sum_comm
  have h3 : traceEnv (((1 : Matrix m m ℂ) ⊗ₖ B) * v) = traceEnv (v * ((1 : Matrix m m ℂ) ⊗ₖ B)) := by
    ext i j
    have e1 : traceEnv (((1 : Matrix m m ℂ) ⊗ₖ B) * v) i j = ∑ k, ∑ l, B k l * v (i, l) (j, k) := by
      simp [traceEnv_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
        Finset.sum_ite_irrel]
    have e2 : traceEnv (v * ((1 : Matrix m m ℂ) ⊗ₖ B)) i j = ∑ k, ∑ l, v (i, l) (j, k) * B k l := by
      rw [Finset.sum_comm]
      simp [traceEnv_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
        Finset.sum_ite_irrel]
    rw [e1, e2]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [liouvillian_apply, map_smul, map_sub, add_mul, mul_add, map_add, map_add, h1, h2, h3,
    add_sub_add_right_eq_sub]

/-- If every matrix invisible now stays invisible to first order, `H` has no coupling. -/
theorem uncoupled_of_invisible (H : Matrix (m × n) (m × n) ℂ)
    (h : ∀ v, traceEnv v = 0 → traceEnv (liouvillian H v) = 0) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨m₀⟩⟩
  · exact ⟨0, 0, by ext ⟨i, _⟩; exact hm.elim i⟩
  rcases isEmpty_or_nonempty n with hn | ⟨⟨n₀⟩⟩
  · exact ⟨0, 0, by ext ⟨_, k⟩; exact hn.elim k⟩
  have hc (v) (hv : traceEnv v = 0) : traceEnv (H * v) = traceEnv (v * H) := by
    have := h v hv
    rw [liouvillian_apply, map_smul, smul_eq_zero, map_sub, sub_eq_zero] at this
    exact this.resolve_left (by simp)
  have hs (a b : m) (k l : n) (i j : m) :
      traceEnv (H * Matrix.single (a, k) (b, l) (1 : ℂ)) i j = if b = j then H (i, l) (a, k) else 0 := by
    rw [traceEnv_apply, Finset.sum_eq_single l]
    · by_cases hb : b = j
      · subst hb; simp
      · rw [if_neg hb]; exact Matrix.mul_single_apply_of_ne _ _ _ _ _ (by simp [Ne.symm hb]) _
    · intro e _ he
      exact Matrix.mul_single_apply_of_ne _ _ _ _ _ (by simp [he]) _
    · simp
  have hs' (a b : m) (k l : n) (i j : m) :
      traceEnv (Matrix.single (a, k) (b, l) (1 : ℂ) * H) i j = if a = i then H (b, l) (j, k) else 0 := by
    rw [traceEnv_apply, Finset.sum_eq_single k]
    · by_cases hb : a = i
      · subst hb; simp
      · rw [if_neg hb]; exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp [Ne.symm hb]) _
    · intro e _ he
      exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp [he]) _
    · simp
  have ht (a b : m) (k l : n) : traceEnv (Matrix.single (a, k) (b, l) (1 : ℂ)) =
      if k = l then Matrix.single a b (1 : ℂ) else 0 := by
    ext i j
    rw [traceEnv_apply]
    by_cases hkl : k = l
    · subst hkl; simp [Matrix.single_apply, ite_and]
    · rw [if_neg hkl]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp only [Matrix.single_apply, Prod.mk.injEq]
      exact if_neg fun hh ↦ hkl (hh.1.2.trans hh.2.2.symm)
  have off (i a : m) (k l : n) (hkl : k ≠ l) :
      H (i, l) (a, k) = if a = i then H (m₀, l) (m₀, k) else 0 := by
    have := congrFun (congrFun (hc (Matrix.single (a, k) (m₀, l) 1) (by rw [ht, if_neg hkl])) i) m₀
    rwa [hs, hs', if_pos rfl] at this
  have diag (i a : m) (k l : n) :
      H (i, k) (a, k) - H (i, l) (a, l) =
        if a = i then H (m₀, k) (m₀, k) - H (m₀, l) (m₀, l) else 0 := by
    have hz : traceEnv (Matrix.single (a, k) (m₀, k) (1 : ℂ) - Matrix.single (a, l) (m₀, l) 1) = 0 := by
      rw [map_sub, ht, ht, if_pos rfl, if_pos rfl, sub_self]
    have := congrFun (congrFun (hc _ hz) i) m₀
    rw [mul_sub, sub_mul, map_sub, map_sub, Matrix.sub_apply, Matrix.sub_apply, hs, hs, hs', hs',
      if_pos rfl, if_pos rfl] at this
    rw [this]; split_ifs <;> simp
  refine ⟨Matrix.of fun i j ↦ H (i, n₀) (j, n₀),
    Matrix.of fun k l ↦ H (m₀, k) (m₀, l) - if k = l then H (m₀, n₀) (m₀, n₀) else 0, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    have := diag i j k n₀
    by_cases hij : i = j
    · subst hij; simp at this ⊢; linear_combination this
    · have h' : ¬ j = i := fun e ↦ hij e.symm
      simp [h', hij] at this ⊢; linear_combination this
  · have := off i j l k (Ne.symm hkl)
    by_cases hij : i = j
    · subst hij; simpa [hkl] using this
    · have h' : ¬ j = i := fun e ↦ hij e.symm
      simpa [hkl, hij, h'] using this

open scoped ComplexOrder in
/-- **When the visible present is enough.** Take any matrix `H` on a finite visible-and-environment
system. Every two evolutions that start from density matrices with the same visible marginal keep
the same visible marginal for ever, exactly when `H = A ⊗ 1 + 1 ⊗ B`, that is, when `H` does not
couple the two parts. With any coupling at all, some hidden difference shows. -/
theorem marginal_self_contained_iff (H : Matrix (m × n) (m × n) ℂ) :
    (∀ ρ₁ ρ₂ : ℝ → Matrix (m × n) (m × n) ℂ,
      ((ρ₁ 0).PosSemidef ∧ (ρ₁ 0).trace = 1) → ((ρ₂ 0).PosSemidef ∧ (ρ₂ 0).trace = 1) →
      (∀ t, HasDerivAt ρ₁ (liouvillian H (ρ₁ t)) t) →
      (∀ t, HasDerivAt ρ₂ (liouvillian H (ρ₂ t)) t) →
      traceEnv (ρ₁ 0) = traceEnv (ρ₂ 0) → ∀ t, traceEnv (ρ₁ t) = traceEnv (ρ₂ t)) ↔
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B := by
  constructor
  · intro h
    apply uncoupled_of_invisible
    have herm (v : Matrix (m × n) (m × n) ℂ) (hv : v.IsHermitian) (h0 : traceEnv v = 0) :
        traceEnv (liouvillian H v) = 0 := by
      set p := (v + 1)ᴴ * (v + 1) with hp
      set q := (v - 1)ᴴ * (v - 1) with hq
      have hpq : p - q = (4 : ℂ) • v := by
        rw [hp, hq, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hv.eq]
        have : (4 : ℂ) • v = v + v + v + v := by module
        rw [this]; noncomm_ring
      have hRpq : traceEnv p = traceEnv q := by
        rw [← sub_eq_zero, ← map_sub, hpq, map_smul, h0, smul_zero]
      have hPp : p.PosSemidef := posSemidef_conjTranspose_mul_self _
      have hPq : q.PosSemidef := posSemidef_conjTranspose_mul_self _
      have htr : p.trace = q.trace := by rw [← trace_traceEnv, hRpq, trace_traceEnv]
      by_cases hc : p.trace = 0
      · have hp0 : p = 0 := by
          rw [hp, (trace_conjTranspose_mul_self_eq_zero_iff (A := v + 1)).mp hc, mul_zero]
        have hq0 : q = 0 := by
          rw [hq, (trace_conjTranspose_mul_self_eq_zero_iff (A := v - 1)).mp (htr ▸ hc), mul_zero]
        have : v = 0 := by
          rw [hp0, hq0, sub_zero] at hpq
          exact (smul_eq_zero.mp hpq.symm).resolve_left (by norm_num)
        rw [this, map_zero, map_zero]
      · have hci : 0 ≤ (p.trace)⁻¹ := inv_nonneg.mpr hPp.trace_nonneg
        obtain ⟨ρ₁, ⟨h10, h1⟩, -⟩ := exists_unique_evolution H ((p.trace)⁻¹ • p)
        obtain ⟨ρ₂, ⟨h20, h2⟩, -⟩ := exists_unique_evolution H ((p.trace)⁻¹ • q)
        have hall := h ρ₁ ρ₂
          ⟨h10 ▸ hPp.smul hci, by rw [h10, trace_smul, smul_eq_mul, inv_mul_cancel₀ hc]⟩
          ⟨h20 ▸ hPq.smul hci, by rw [h20, trace_smul, ← htr, smul_eq_mul, inv_mul_cancel₀ hc]⟩
          h1 h2 (by rw [h10, h20, map_smul, map_smul, hRpq])
        have hd1 := hasDerivAt_traceEnv h1 0
        have hd2 := hasDerivAt_traceEnv h2 0
        rw [← funext hall] at hd2
        have := hd1.unique hd2
        rw [h10, h20, ← sub_eq_zero, ← map_sub, ← map_sub, ← smul_sub, hpq, map_smul, map_smul,
          map_smul, map_smul] at this
        exact ((smul_eq_zero.mp this).resolve_left (inv_ne_zero hc) |> smul_eq_zero.mp).resolve_left
          (by norm_num)
    intro v h0
    have h0' : traceEnv vᴴ = 0 := by rw [traceEnv_conjTranspose, h0, conjTranspose_zero]
    have ha := herm (v + vᴴ) (isHermitian_add_transpose_self v) (by rw [map_add, h0, h0', add_zero])
    have hb := herm (Complex.I • (v - vᴴ)) (by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        RCLike.star_def, Complex.conj_I]
      module) (by rw [map_smul, map_sub, h0, h0', sub_zero, smul_zero])
    have hv : v = (1 / 2 : ℂ) • ((v + vᴴ) + (-Complex.I) • (Complex.I • (v - vᴴ))) := by
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]; module
    rw [hv, map_smul, map_smul, map_add, map_add, map_smul (liouvillian H), map_smul traceEnv, ha, hb]
    simp
  · rintro ⟨A, B, rfl⟩ ρ₁ ρ₂ - - h1 h2 h0 t
    let f : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
      -Complex.I • (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A)
    have hz (s : ℝ) : HasDerivAt (fun s ↦ traceEnv (ρ₁ s) - traceEnv (ρ₂ s))
        (realCLM f (traceEnv (ρ₁ s) - traceEnv (ρ₂ s))) s := by
      refine ((hasDerivAt_traceEnv h1 s).sub (hasDerivAt_traceEnv h2 s)).congr_deriv ?_
      rw [traceEnv_liouvillian_uncoupled, traceEnv_liouvillian_uncoupled, map_sub]
      rfl
    have := linear_solution (realCLM f) _ hz t
    simp only [h0, sub_self, map_zero] at this
    exact sub_eq_zero.mp this
end Coupling

section Diamond
open Matrix

/-- Four places in a diamond: `0` joined to `1` and `2`, both joined to `3`, the last link with
sign `s`. -/
def diamond (s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, s; 0, 1, s, 0]

/-- **A present route can stay dark.** With one link reversed, the two routes from `0` to `3` cancel
in every power, though `3` is two links from `0`. With the link restored, two steps already show. -/
theorem dark_route : (∀ k, (diamond (-1) ^ k) 3 0 = 0) ∧ (diamond 1 ^ 2) 3 0 = 2 := by
  constructor
  · intro k
    have h2 : diamond (-1) ^ 2 = (2 : ℤ) • 1 := by decide
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [pow_mul, h2, smul_pow, one_pow]; simp
    · rw [pow_succ, pow_mul, h2, smul_pow, one_pow, smul_mul_assoc, one_mul]; simp [diamond]
  · decide
end Diamond

end HiddenState
