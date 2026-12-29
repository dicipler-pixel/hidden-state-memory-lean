/-
Jeromie Beasley. Released under the MIT licence (file LICENSE).
-/
module

public import HiddenState.Forget
public import HiddenState.Rank
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# What the memory kernel shows of the hidden start

The memory equation has a kernel, which acts on the visible past, and a source, which carries the
hidden start. The kernel depends on the reference matrix `τ`. How much does it say about the source?

* If `H` is Hermitian and `τ` has no empty level, the kernel is silent exactly when there is no
  coupling.
* If `τ` has an empty level, a coupled system can have a silent kernel.
* If `H` is Hermitian and `τ` is evenly mixed, the kernel counts everything: the rank of its table of readings is the
  number of hidden directions the source can ever show.
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace Matrix

/-- A read-out of an exponential is the exponential series of its readings. -/
theorem readout_hasSum {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (b : V →L[ℝ] U) (d : V →L[ℝ] V)
    (y : V) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • b ((d ^ k) y)) (b (exp (t • d) y)) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • d)).mapL
    (b.comp (ContinuousLinearMap.apply ℝ V y))
  have e : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • b ((d ^ k) y)) = fun k : ℕ ↦
      (b.comp (ContinuousLinearMap.apply ℝ V y)) ((k.factorial : ℝ)⁻¹ • (t • d) ^ k) := by
    funext k
    rw [map_smul, smul_pow, map_smul, smul_smul]; rfl
  rw [e]; exact hs

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Defs
variable {m n : Type*} [Fintype m] [Fintype n]

theorem visibleKernel_eq_source (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (t : ℝ)
    (σ : Matrix m m ℂ) :
    visibleKernel H τ t σ = hiddenSource H τ t (liouvillian H (attachRef τ σ)) := rfl

theorem realCLM_pow (f : Module.End ℂ (Matrix (m × n) (m × n) ℂ)) (k : ℕ)
    (x : Matrix (m × n) (m × n) ℂ) : (realCLM f ^ k) x = (f ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih _

/-- The source is silent at all later times exactly when every reading vanishes. -/
theorem mem_silentStarts_iff (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ρ₀ ∈ silentStarts H τ ↔ ∀ t : ℝ, 0 ≤ t → hiddenSource H τ t ρ₀ = 0 := by
  have : CompleteSpace (Matrix (m × n) (m × n) ℂ) := FiniteDimensional.completeSpace ℂ _
  let L := realCLM (liouvillian H)
  let Q := realCLM (irrelevantProj (m := m) τ)
  have h := kernel_silent_iff (realCLM (traceEnv (m := m) (n := n)) ∘L L ∘L Q) (Q ∘L L ∘L Q) (Q ρ₀)
  rw [silentStarts, Submodule.mem_iInf]
  refine Iff.trans (forall_congr' fun k ↦ ?_) h.symm
  have e : (Q ∘L L ∘L Q) = realCLM (irrelevantProj (m := m) τ * liouvillian H *
      irrelevantProj (m := m) τ) := rfl
  rw [e, realCLM_pow]
  rfl

/-- The kernel is the exponential series of its readings, so the readings are its time derivatives
at lag `0`. -/
theorem visibleKernel_hasSum (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (t : ℝ)
    (σ : Matrix m m ℂ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • memoryReading H τ k σ)
      (visibleKernel H τ t σ) := by
  have : CompleteSpace (Matrix (m × n) (m × n) ℂ) := FiniteDimensional.completeSpace ℂ _
  let L := realCLM (liouvillian H)
  let Q := realCLM (irrelevantProj (m := m) τ)
  have h := readout_hasSum (realCLM (traceEnv (m := m) (n := n)) ∘L L ∘L Q) (Q ∘L L ∘L Q)
    (Q (L (attachRef τ σ))) t
  have e : (Q ∘L L ∘L Q) = realCLM (irrelevantProj (m := m) τ * liouvillian H *
      irrelevantProj (m := m) τ) := rfl
  simp only [e, realCLM_pow] at h
  exact h
end Defs

section Silent
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Without coupling the hidden source is silent, for any reference of trace one. -/
theorem hiddenSource_uncoupled (A : Matrix m m ℂ) (B τ : Matrix n n ℂ) (hτ : τ.trace = 1) (t : ℝ)
    (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    hiddenSource (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) τ t ρ₀ = 0 := by
  have h (v) : traceEnv (irrelevantProj (m := m) τ v) = 0 := by
    simp [irrelevantProj, traceEnv_attachRef τ hτ]
  simp only [hiddenSource, realCLM_apply]
  rw [traceEnv_liouvillian_uncoupled, h]; simp

/-- The column that places the visible vector `u` beside the environment. -/
def lift (u : m → ℂ) : Matrix (m × n) n ℂ := Matrix.of fun p l ↦ if p.2 = l then u p.1 else 0

omit [Fintype m] [DecidableEq m] in
theorem lift_mul (u : m → ℂ) (X : Matrix n n ℂ) (i : m) (k l : n) :
    ((lift u : Matrix (m × n) n ℂ) * X) (i, k) l = u i * X k l := by
  simp [lift, Matrix.mul_apply]

omit [Fintype m] [DecidableEq m] in
theorem attachRef_vecMulVec (u : m → ℂ) (τ : Matrix n n ℂ) :
    attachRef τ (vecMulVec u (star u)) = (lift u : Matrix (m × n) n ℂ) * τ * (lift u)ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.mul_apply]
  simp only [lift_mul]
  simp [attachRef, lift, vecMulVec_apply, mul_right_comm]

omit [DecidableEq m] in
/-- Entries of the environment block of `X` between the visible vectors `v` and `u`. -/
theorem block_apply (v u : m → ℂ) (X : Matrix (m × n) (m × n) ℂ) (k l : n) :
    ((lift v)ᴴ * X * (lift u : Matrix (m × n) n ℂ) : Matrix n n ℂ) k l =
      ∑ i, ∑ j, star (v i) * X (i, k) (j, l) * u j := by
  have h1 (q : m × n) : ((lift v : Matrix (m × n) n ℂ)ᴴ * X) k q = ∑ i, star (v i) * X (i, k) q := by
    simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite, ite_mul]
  have h2 (Y : Matrix n (m × n) ℂ) :
      (Y * (lift u : Matrix (m × n) n ℂ)) k l = ∑ j, Y k (j, l) * u j := by
    simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]
  rw [h2, Finset.sum_comm]
  simp only [h1, Finset.sum_mul]

omit [DecidableEq m] in
theorem quad_traceEnv (v u : m → ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    star v ⬝ᵥ (traceEnv X *ᵥ u) = ((lift v)ᴴ * X * (lift u : Matrix (m × n) n ℂ) : Matrix n n ℂ).trace := by
  simp only [Matrix.trace, Matrix.diag, block_apply]
  simp only [dotProduct, mulVec, traceEnv_apply, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset n))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset n))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

omit [DecidableEq m] in
theorem lift_star_mul_lift (v u : m → ℂ) :
    (lift v)ᴴ * (lift u : Matrix (m × n) n ℂ) = (star v ⬝ᵥ u) • (1 : Matrix n n ℂ) := by
  ext k l
  by_cases h : k = l
  · simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, dotProduct, h, apply_ite, ite_mul]
  · have h' : ¬ l = k := fun e ↦ h e.symm
    simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, dotProduct, h, h', apply_ite, ite_mul]

/-- The mean of `H` over the reference `τ`: the visible part of the coupling. -/
def meanField (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) : Matrix m m ℂ :=
  traceEnv (H * attachRef τ 1)

omit [DecidableEq n] in
theorem traceEnv_mul_attachRef (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (s : Matrix m m ℂ) : traceEnv (H * attachRef τ s) = meanField H τ * s := by
  ext i j
  simp only [meanField, traceEnv_apply, Matrix.mul_apply, attachRef, Fintype.sum_prod_type,
    LinearMap.coe_mk, AddHom.coe_mk, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

omit [DecidableEq n] in
theorem traceEnv_attachRef_mul {H : Matrix (m × n) (m × n) ℂ} {τ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hτ : τ.IsHermitian) (s : Matrix m m ℂ) :
    traceEnv (attachRef τ s * H) = s * (meanField H τ)ᴴ := by
  have h : attachRef τ s * H = (H * attachRef τ sᴴ)ᴴ := by
    rw [conjTranspose_mul, hH.eq]
    congr 1
    change _ = (sᴴ ⊗ₖ τ)ᴴ
    rw [conjTranspose_kronecker, hτ.eq, conjTranspose_conjTranspose]; rfl
  rw [h, traceEnv_conjTranspose, traceEnv_mul_attachRef, conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq m] in
theorem sandwich (u v : m → ℂ) (M N : Matrix m m ℂ) :
    star v ⬝ᵥ ((M * vecMulVec u (star u) * N) *ᵥ v) =
      (star v ⬝ᵥ (M *ᵥ u)) * (star u ⬝ᵥ (N *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, dotProduct_mulVec (star u)]
  simp [dotProduct_smul, mul_comm]

theorem meanField_quad (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (u v : m → ℂ) :
    star v ⬝ᵥ (meanField H τ *ᵥ u) =
      ((lift v)ᴴ * H * (lift u : Matrix (m × n) n ℂ) * τ : Matrix n n ℂ).trace := by
  have h : attachRef τ (1 : Matrix m m ℂ) * (lift u : Matrix (m × n) n ℂ) = lift u * τ := by
    ext ⟨i, k⟩ l
    rw [lift_mul]
    simp [attachRef, lift, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  rw [meanField, quad_traceEnv]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc H, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- **The first reading of the kernel is a variance.** Start the visible part in `u u†` and read it
along `v ⊥ u`. The kernel at lag `0` gives twice the variance, in the reference `τ`, of the block of
`H` that carries `u` to `v`. -/
theorem first_reading_variance {H : Matrix (m × n) (m × n) ℂ} {τ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hτ : τ.IsHermitian) (hτ1 : τ.trace = 1) (u v : m → ℂ)
    (huv : star v ⬝ᵥ u = 0) (B : Matrix n n ℂ)
    (hB : B = (lift v)ᴴ * H * (lift u : Matrix (m × n) n ℂ)) :
    star v ⬝ᵥ (memoryReading H τ 0 (vecMulVec u (star u)) *ᵥ v) =
      2 * ((B * τ * Bᴴ).trace - (B * τ).trace * star (B * τ).trace) := by
  have hvu : star u ⬝ᵥ v = 0 := by
    rw [star_dotProduct, huv, star_zero]
  set P := attachRef τ (vecMulVec u (star u)) with hP
  set h := meanField H τ with hh
  set S := vecMulVec u (star u) with hS
  set s := traceEnv (liouvillian H P) with hs
  have hBH : Bᴴ = (lift u)ᴴ * H * (lift v : Matrix (m × n) n ℂ) := by
    rw [hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have e0 : memoryReading H τ 0 S =
      traceEnv (liouvillian H (liouvillian H P)) - traceEnv (liouvillian H (attachRef τ s)) := by
    change traceEnv (liouvillian H (irrelevantProj τ (irrelevantProj τ (liouvillian H P)))) = _
    rw [irrelevantProj_idem τ hτ1, ← map_sub, ← map_sub]
    rfl
  have e1 (x : Matrix m m ℂ) : traceEnv (liouvillian H (attachRef τ x)) =
      -Complex.I • (h * x - x * hᴴ) := by
    rw [liouvillian_apply, map_smul, map_sub, traceEnv_mul_attachRef, traceEnv_attachRef_mul hH hτ]
  have e2 : traceEnv (liouvillian H (attachRef τ s)) =
      -(h * h * S - (2 : ℂ) • (h * S * hᴴ) + S * (hᴴ * hᴴ)) := by
    rw [e1, hs, hP, e1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_sub,
      smul_smul, neg_mul_neg, Complex.I_mul_I, Matrix.mul_assoc]
    module
  have e3 : liouvillian H (liouvillian H P) =
      -(H * H * P - (2 : ℂ) • (H * P * H) + P * (H * H)) := by
    simp only [liouvillian_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, Matrix.mul_assoc]
    module
  have q1 (M : Matrix m m ℂ) : star v ⬝ᵥ ((M * S) *ᵥ v) = 0 := by
    have := sandwich u v M 1
    rwa [Matrix.mul_one, one_mulVec, hvu, mul_zero] at this
  have q2 (M : Matrix m m ℂ) : star v ⬝ᵥ ((S * M) *ᵥ v) = 0 := by
    have := sandwich u v 1 M
    rwa [Matrix.one_mul, one_mulVec, huv, zero_mul] at this
  have q3 : star v ⬝ᵥ ((h * S * hᴴ) *ᵥ v) = (B * τ).trace * star (B * τ).trace := by
    rw [sandwich, hh, meanField_quad, ← hB]
    congr 1
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
      meanField_quad, ← hB]
  have hz : (lift v)ᴴ * (lift u : Matrix (m × n) n ℂ) = (0 : Matrix n n ℂ) := by
    rw [lift_star_mul_lift, huv, zero_smul]
  have hz' : (lift u)ᴴ * (lift v : Matrix (m × n) n ℂ) = (0 : Matrix n n ℂ) := by
    rw [lift_star_mul_lift, hvu, zero_smul]
  have p1 : star v ⬝ᵥ (traceEnv (H * H * P) *ᵥ v) = 0 := by
    rw [quad_traceEnv, hP, attachRef_vecMulVec]
    simp only [Matrix.mul_assoc, hz', Matrix.mul_zero, Matrix.trace_zero]
  have p2 : star v ⬝ᵥ (traceEnv (P * (H * H)) *ᵥ v) = 0 := by
    rw [quad_traceEnv, hP, attachRef_vecMulVec]
    simp only [← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.trace_zero]
  have p3 : star v ⬝ᵥ (traceEnv (H * P * H) *ᵥ v) = (B * τ * Bᴴ).trace := by
    rw [quad_traceEnv, hP, attachRef_vecMulVec, hBH, hB]
    simp only [Matrix.mul_assoc]
  rw [e0, e2, e3]
  simp only [map_neg, map_add, map_sub, map_smul, sub_mulVec, neg_mulVec, add_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_neg, dotProduct_add, dotProduct_smul, p1, p2, p3, q1, q2, q3,
    smul_eq_mul]
  ring

open scoped ComplexOrder in
/-- A variance in a reference with no empty level vanishes only for a multiple of the identity. -/
theorem scalar_of_variance_zero {τ : Matrix n n ℂ} (hτ : τ.PosDef) (hτ1 : τ.trace = 1)
    (B : Matrix n n ℂ) (h : (B * τ * Bᴴ).trace - (B * τ).trace * star (B * τ).trace = 0) :
    B = (B * τ).trace • (1 : Matrix n n ℂ) := by
  set z := (B * τ).trace with hz
  set D := B - z • (1 : Matrix n n ℂ) with hD
  have hz' : (τ * Bᴴ).trace = star z := by
    rw [hz, ← trace_conjTranspose, conjTranspose_mul, hτ.isHermitian.eq]
  have h0 : (D * τ * Dᴴ).trace = 0 := by
    have : D * τ * Dᴴ = B * τ * Bᴴ - star z • (B * τ) - z • (τ * Bᴴ) + (z * star z) • τ := by
      rw [hD, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      module
    rw [this, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, ← hz, hz', hτ1]
    simp only [smul_eq_mul]
    linear_combination h
  have hp : (D * τ * Dᴴ).PosSemidef := hτ.posSemidef.mul_mul_conjTranspose_same D
  have h1 : D * τ * Dᴴ = 0 := hp.trace_eq_zero_iff.mp h0
  have h2 : Dᴴ = 0 := by
    ext k l
    by_contra hne
    have hx : Dᴴ *ᵥ Pi.single l 1 ≠ 0 := fun e ↦ hne (by simpa using congrFun e k)
    have := hτ.dotProduct_mulVec_pos hx
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      h1] at this
    simp at this
  have h3 : D = 0 := by simpa using congrArg conjTranspose h2
  exact sub_eq_zero.mp h3

/-- If every block of `H` between orthogonal visible vectors is a multiple of the identity, `H` has
no coupling. -/
theorem uncoupled_of_blocks (H : Matrix (m × n) (m × n) ℂ)
    (h : ∀ u v : m → ℂ, star v ⬝ᵥ u = 0 → ∃ z : ℂ,
      (lift v)ᴴ * H * (lift u : Matrix (m × n) n ℂ) = z • (1 : Matrix n n ℂ)) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by ext ⟨i, _⟩; exact hm.elim i⟩
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k₀⟩⟩
  · exact ⟨0, 0, by ext ⟨_, k⟩; exact hn.elim k⟩
  have off (i j : m) (hij : i ≠ j) (k l : n) :
      H (i, k) (j, l) = if k = l then H (i, k₀) (j, k₀) else 0 := by
    obtain ⟨z, hz⟩ := h (Pi.single j 1) (Pi.single i 1) (by simp [hij])
    have key (k l : n) : H (i, k) (j, l) = z * (1 : Matrix n n ℂ) k l := by
      have := congrFun (congrFun hz k) l
      rw [block_apply] at this
      simpa [Pi.single_apply, Finset.sum_ite_eq', apply_ite] using this
    rw [key, key k₀ k₀]; simp [Matrix.one_apply]
  have dia (i j : m) (k l : n) :
      H (i, k) (i, l) - H (j, k) (j, l) =
        if k = l then H (i, k₀) (i, k₀) - H (j, k₀) (j, k₀) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    obtain ⟨z, hz⟩ := h (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
      (by simp [dotProduct_add, hij, Ne.symm hij])
    have key (k l : n) : H (i, k) (i, l) + H (i, k) (j, l) - (H (j, k) (i, l) + H (j, k) (j, l)) =
        z * (1 : Matrix n n ℂ) k l := by
      have sR (f : m → ℂ) : ∑ x, f x * (Pi.single i 1 + Pi.single j 1 : m → ℂ) x = f i + f j := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        simp [Pi.single_apply]
      have sL (f : m → ℂ) :
          ∑ x, star ((Pi.single i 1 - Pi.single j 1 : m → ℂ) x) * f x = f i - f j := by
        simp only [Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
        simp [Pi.single_apply, apply_ite]
      have := congrFun (congrFun hz k) l
      rw [block_apply] at this
      simp only [sR, ← mul_add] at this
      rw [sL (fun x ↦ H (x, k) (i, l) + H (x, k) (j, l))] at this
      exact this
    have a := key k l
    have b := key k₀ k₀
    rw [off i j hij, off j i (Ne.symm hij)] at a
    by_cases hkl : k = l
    · subst hkl
      rw [off i j hij, off j i (Ne.symm hij)] at b
      simp only [ite_true, Matrix.one_apply_eq] at a b ⊢; linear_combination a - b
    · simp only [hkl, ite_false, Matrix.one_apply_ne hkl] at a ⊢; linear_combination a
  refine ⟨Matrix.of fun i j ↦ H (i, k₀) (j, k₀),
    Matrix.of fun k l ↦ H (i₀, k) (i₀, l) - if k = l then H (i₀, k₀) (i₀, k₀) else 0, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst hij
    have := dia i i₀ k l
    by_cases hkl : k = l
    · simp [hkl] at this ⊢; linear_combination this
    · simp [hkl] at this ⊢; linear_combination this
  · rw [off i j hij]; simp [hij, Matrix.one_apply]

open scoped ComplexOrder in
/-- **With no empty level, memory is silent exactly when nothing is coupled.** Let `H` be Hermitian
and let the reference `τ` be positive definite with trace one. If the memory kernel vanishes at lag
`0` on every visible matrix, then `H = A ⊗ 1 + 1 ⊗ B`; and in that case it vanishes at every lag. -/
theorem kernel_silent_iff_uncoupled (H : Matrix (m × n) (m × n) ℂ) (hH : H.IsHermitian)
    (τ : Matrix n n ℂ) (hτ : τ.PosDef) (hτ1 : τ.trace = 1) :
    ((∀ σ, visibleKernel H τ 0 σ = 0) ↔ ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) ∧
    ((∀ σ, visibleKernel H τ 0 σ = 0) ↔ ∀ t σ, visibleKernel H τ t σ = 0) := by
  have h1 : (∀ σ, visibleKernel H τ 0 σ = 0) → ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B := by
    intro h
    refine uncoupled_of_blocks H fun u v huv ↦ ⟨_, scalar_of_variance_zero hτ hτ1 _ ?_⟩
    have hr : memoryReading H τ 0 (vecMulVec u (star u)) = 0 := by
      have := h (vecMulVec u (star u))
      simp only [visibleKernel, zero_smul, exp_zero] at this
      exact this
    have := first_reading_variance hH hτ.isHermitian hτ1 u v huv _ rfl
    rw [hr, zero_mulVec, dotProduct_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left two_ne_zero
  have h2 : (∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) → ∀ t σ, visibleKernel H τ t σ = 0 := by
    rintro ⟨A, B, rfl⟩ t σ
    exact hiddenSource_uncoupled A B τ hτ1 t _
  exact ⟨⟨h1, fun h σ ↦ h2 h 0 σ⟩, ⟨fun h ↦ h2 (h1 h), fun h σ ↦ h 0 σ⟩⟩

end Silent

section EmptyLevel

open scoped ComplexOrder in
/-- **An empty level can hide a coupling.** For the coupling `Z ⊗ Z` and the reference with all its
weight in level `0`, the memory kernel is silent at every lag, although `Z ⊗ Z` is not of the form
`A ⊗ 1 + 1 ⊗ B` and the density matrix `tilted` has a hidden source that is not zero. -/
theorem empty_level_hides_coupling :
    (∀ t σ, visibleKernel zz (Matrix.diagonal ![1, 0]) t σ = 0) ∧
      (¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
        zz = A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) ∧
      (tilted.PosSemidef ∧ tilted.trace = 1) ∧
      hiddenSource zz (Matrix.diagonal ![1, 0]) 0 tilted ≠ 0 := by
  refine ⟨fun t σ ↦ ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · have h : irrelevantProj (Matrix.diagonal ![1, 0])
        (liouvillian zz (attachRef (Matrix.diagonal ![1, 0]) σ)) = 0 := by
      ext ⟨i, k⟩ ⟨j, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [irrelevantProj, liouvillian_apply, attachRef, traceEnv_apply, zz]
    simp only [visibleKernel, realCLM_apply, h, map_zero]
  · rintro ⟨A, B, h⟩
    have e (i k) := congrFun (congrFun h (i, k)) (i, k)
    have h1 := e 0 0
    have h2 := e 0 1
    have h3 := e 1 0
    have h4 := e 1 1
    simp [zz] at h1 h2 h3 h4
    have : (4 : ℂ) = 0 := by linear_combination h1 + h4 - h2 - h3
    norm_num at this
  · have : tilted = (1 / 2 : ℂ) • vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.2 = 1 then (1 : ℂ) else 0)
        (star fun p : Fin 2 × Fin 2 ↦ if p.2 = 1 then (1 : ℂ) else 0) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      fin_cases k <;> fin_cases l <;> simp [tilted, vecMulVec_apply]
    rw [this]
    exact (posSemidef_vecMulVec_self_star _).smul (by rw [Complex.le_def]; norm_num)
  · simp [tilted, Matrix.trace, Fintype.sum_prod_type]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [hiddenSource, irrelevantProj, liouvillian_apply, attachRef, traceEnv_apply, zz, tilted,
      Fin.sum_univ_two] at this
    norm_num at this
end EmptyLevel

section Count
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A linear map between matrix spaces, written on matrix units. -/
noncomputable abbrev onUnits {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (f : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) : Matrix (q × q) (p × p) ℂ :=
  LinearMap.toMatrix (Matrix.stdBasis ℂ p p) (Matrix.stdBasis ℂ q q) f

theorem onUnits_apply {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (f : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (x : q × q) (y : p × p) :
    onUnits f x y = f (Matrix.single y.1 y.2 1) x.1 x.2 := by
  rw [onUnits, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Module.Basis.reindex, Module.Basis.map]

theorem onUnits_traceEnv_adjoint :
    (onUnits (traceEnv (m := m) (n := n)))ᴴ = onUnits (attachRef (1 : Matrix n n ℂ)) := by
  ext ⟨⟨i, k⟩, ⟨j, l⟩⟩ ⟨a, b⟩
  rw [conjTranspose_apply, onUnits_apply, onUnits_apply]
  simp only [traceEnv_apply, attachRef, LinearMap.coe_mk, AddHom.coe_mk, kroneckerMap_apply,
    Matrix.single_apply, Prod.mk.injEq, Matrix.one_apply]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, eq_comm, ite_and]

theorem onUnits_liouvillian_adjoint {H : Matrix (m × n) (m × n) ℂ} (hH : H.IsHermitian) :
    (onUnits (liouvillian H))ᴴ = -onUnits (liouvillian H) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hs (x y) : star (H x y) = H y x := hH.apply y x
  have hl (x y z w : m × n) : (H * Matrix.single x y (1 : ℂ)) z w = if y = w then H z x else 0 := by
    by_cases h : y = w
    · subst h; simp
    · simp only [h, ite_false]; exact Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h) _
  have hr (x y z w : m × n) : (Matrix.single x y (1 : ℂ) * H) z w = if x = z then H y w else 0 := by
    by_cases h : x = z
    · subst h; simp
    · simp only [h, ite_false]; exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h) _
  rw [conjTranspose_apply, Matrix.neg_apply, onUnits_apply, onUnits_apply]
  simp only [liouvillian_apply, Matrix.smul_apply, Matrix.sub_apply, hl, hr, smul_eq_mul, star_mul',
    star_sub, star_neg]
  rw [apply_ite star, apply_ite star, hs, hs, star_zero, RCLike.star_def, Complex.conj_I]
  simp only [eq_comm (a := b), eq_comm (a := a)]
  ring

theorem onUnits_comp {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] [DecidableEq p]
    [DecidableEq q] [DecidableEq r] (g : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ)
    (f : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) : onUnits (g ∘ₗ f) = onUnits g * onUnits f :=
  LinearMap.toMatrix_comp _ _ _ _ _

theorem onUnits_pow {p : Type*} [Fintype p] [DecidableEq p] (f : Module.End ℂ (Matrix p p ℂ))
    (k : ℕ) : onUnits (f ^ k) = onUnits f ^ k :=
  (LinearMap.toMatrix_pow _ _ _).symm

/-- The evenly mixed reference. -/
noncomputable def mixed (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ :=
  (Fintype.card n : ℂ)⁻¹ • 1

omit [Fintype m] [DecidableEq m] in
theorem attachRef_mixed : attachRef (m := m) (mixed n) =
    (Fintype.card n : ℂ)⁻¹ • attachRef (1 : Matrix n n ℂ) := by
  ext σ : 1
  exact kronecker_smul _ _ _

theorem onUnits_irrelevantProj_adjoint :
    (onUnits (irrelevantProj (m := m) (mixed n)))ᴴ = onUnits (irrelevantProj (m := m) (mixed n)) := by
  have h : onUnits (irrelevantProj (m := m) (mixed n)) = 1 - (Fintype.card n : ℂ)⁻¹ •
      (onUnits (attachRef (m := m) (1 : Matrix n n ℂ)) * onUnits (traceEnv (m := m) (n := n))) := by
    rw [← onUnits_comp, irrelevantProj, attachRef_mixed, LinearMap.smul_comp, onUnits, map_sub,
      map_smul]
    congr 1
    exact LinearMap.toMatrix_one _
  rw [h, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
    ← onUnits_traceEnv_adjoint, conjTranspose_conjTranspose]
  simp

/-- With the evenly mixed reference the memory of a Hermitian `H` is a reciprocal component. -/
theorem reciprocal_mixed {H : Matrix (m × n) (m × n) ℂ} (hH : H.IsHermitian) :
    let Q := irrelevantProj (m := m) (mixed n)
    Reciprocal (onUnits (traceEnv ∘ₗ liouvillian H ∘ₗ Q)) (onUnits (Q * liouvillian H * Q))
      (onUnits (Q ∘ₗ liouvillian H ∘ₗ attachRef (m := m) (1 : Matrix n n ℂ))) := by
  intro Q
  have hq : (onUnits Q)ᴴ = onUnits Q := onUnits_irrelevantProj_adjoint
  have e : onUnits (Q * liouvillian H * Q) = onUnits Q * onUnits (liouvillian H) * onUnits Q := by
    rw [← onUnits_comp, ← onUnits_comp]; rfl
  constructor
  · rw [e, conjTranspose_mul, conjTranspose_mul, hq, onUnits_liouvillian_adjoint hH]
    simp [Matrix.mul_assoc]
  · rw [onUnits_comp, onUnits_comp, onUnits_comp, onUnits_comp, conjTranspose_mul, conjTranspose_mul,
      hq, onUnits_liouvillian_adjoint hH, ← onUnits_traceEnv_adjoint, conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc]

omit [DecidableEq m] in
theorem sourceReading_eq (H : Matrix (m × n) (m × n) ℂ) (hτ : (mixed n).trace = 1) (k : ℕ) :
    sourceReading (m := m) H (mixed n) k = (traceEnv ∘ₗ liouvillian H ∘ₗ irrelevantProj (mixed n)) ∘ₗ
      ((irrelevantProj (mixed n) * liouvillian H * irrelevantProj (mixed n)) ^ k) := by
  set Q := irrelevantProj (m := m) (mixed n) with hQ
  have hi : Q * Q = Q := LinearMap.ext (irrelevantProj_idem (mixed n) hτ)
  have h : Q * (Q * liouvillian H * Q) ^ k * Q = Q * (Q * liouvillian H * Q) ^ k := by
    cases k with
    | zero => simp [hi]
    | succ k => rw [pow_succ]; simp only [mul_assoc, hi]
  change traceEnv ∘ₗ (liouvillian H * Q * (Q * liouvillian H * Q) ^ k * Q) = _
  rw [mul_assoc (liouvillian H), mul_assoc (liouvillian H), h]
  rfl

/-- **The mixed kernel counts what the source can show.** Let `H` be Hermitian and take the evenly
mixed reference. The rank of the table of kernel readings equals the dimension of the space of
initial matrices modulo those whose hidden source is silent. The table has `N` block rows and columns,
with `N` the number of entries of a joint matrix. So the memory seen from uncorrelated starts with an
evenly mixed environment already counts every hidden direction that any start can show. -/
theorem rank_memoryTable_mixed [Nonempty n] (H : Matrix (m × n) (m × n) ℂ) (hH : H.IsHermitian) :
    (memoryTable H (mixed n) (Fintype.card ((m × n) × (m × n)))).rank =
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ silentStarts H (mixed n)) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hτ : (mixed n).trace = 1 := by
    rw [mixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hn]
  set Q := irrelevantProj (m := m) (mixed n) with hQ
  have hR := reciprocal_mixed (n := n) hH
  set b := onUnits (traceEnv ∘ₗ liouvillian H ∘ₗ Q) with hb
  set d := onUnits (Q * liouvillian H * Q) with hd
  set c := onUnits (Q ∘ₗ liouvillian H ∘ₗ attachRef (m := m) (1 : Matrix n n ℂ)) with hc
  set N := Fintype.card ((m × n) × (m × n)) with hN
  have hread (k : ℕ) : onUnits (sourceReading (m := m) H (mixed n) k) = b * d ^ k := by
    rw [sourceReading_eq H hτ, onUnits_comp, onUnits_pow]
  have hiQ (x) : Q (Q x) = Q x := irrelevantProj_idem (mixed n) hτ x
  have hmem (k : ℕ) : onUnits (memoryReading (m := m) H (mixed n) k) =
      (Fintype.card n : ℂ)⁻¹ • moment b d c k := by
    have : memoryReading (m := m) H (mixed n) k = (Fintype.card n : ℂ)⁻¹ •
        (sourceReading H (mixed n) k ∘ₗ (Q ∘ₗ liouvillian H ∘ₗ attachRef (1 : Matrix n n ℂ))) := by
      ext σ : 1
      simp only [memoryReading, attachRef_mixed, sourceReading, LinearMap.comp_apply,
        LinearMap.smul_apply, map_smul, mul_apply_eq_comp]
      rw [← hQ, hiQ]
    rw [this, onUnits, map_smul]
    congr 1
    exact (onUnits_comp _ _).trans (by rw [hread, moment])
  let D : Matrix (Fin N × (m × m)) (Fin N × (m × m)) ℂ :=
    Matrix.diagonal fun p ↦ (-1) ^ ((p.1 : ℕ) + 1) * (Fintype.card n : ℂ)⁻¹
  have hT : memoryTable H (mixed n) N = D * signedTable b d c N := by
    ext p q
    rw [Matrix.diagonal_mul, memoryTable, Matrix.of_apply, ← onUnits_apply, hmem, signedTable,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have : ((-1 : ℂ) ^ ((p.1 : ℕ) + 1)) * (-1) ^ ((p.1 : ℕ) + 1) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(Fintype.card n : ℂ)⁻¹ * moment b d c (p.1 + q.1) p.2 q.2) * this
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hn)
  rw [hT, rank_mul_eq_right_of_isUnit_det _ _ hD, hR.rank_eq]
  let e := (Matrix.stdBasis ℂ (m × n) (m × n)).equivFun
  refine (LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ e ?_)).symm
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_dark, silentStarts,
    Submodule.mem_iInf]
  refine forall_congr' fun k ↦ ?_
  rw [← hread, LinearMap.mem_ker]
  have h := LinearMap.toMatrix_mulVec_repr (Matrix.stdBasis ℂ (m × n) (m × n))
    (Matrix.stdBasis ℂ m m) (sourceReading H (mixed n) k) x
  change _ ↔ onUnits (sourceReading H (mixed n) k) *ᵥ ((Matrix.stdBasis ℂ (m × n) (m × n)).repr x) = 0
  rw [h]
  constructor
  · intro h0; rw [h0]; simp
  · intro h0
    exact (Matrix.stdBasis ℂ m m).repr.map_eq_zero_iff.mp (FunLike.coe_zero_iff.mp h0)

theorem pow_succ_apply' {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (k : ℕ)
    (x : V) : (f ^ (k + 1)) x = f ((f ^ k) x) := by rw [pow_succ']; rfl

omit [DecidableEq m] [DecidableEq n] in
/-- A joint matrix never shows exactly when its evolution has zero partial trace at all times. -/
theorem mem_neverSeen_iff (H ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ρ₀ ∈ neverSeen H ↔ ∀ ρ : ℝ → Matrix (m × n) (m × n) ℂ,
      (∀ t, HasDerivAt ρ (liouvillian H (ρ t)) t) → ρ 0 = ρ₀ → ∀ t, traceEnv (ρ t) = 0 := by
  have : CompleteSpace (Matrix (m × n) (m × n) ℂ) := FiniteDimensional.completeSpace ℂ _
  let L := realCLM (liouvillian H)
  let b := realCLM (traceEnv (m := m) (n := n))
  have hread (k : ℕ) : b ((L ^ k) ρ₀) = traceEnv ((liouvillian H ^ k) ρ₀) :=
    congrArg traceEnv (realCLM_pow (liouvillian H) k ρ₀)
  simp only [neverSeen, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h ρ hρ h0 t
    have e : ρ t = exp (t • L) ρ₀ := by rw [← h0]; exact linear_solution L ρ hρ t
    have hs := readout_hasSum b L ρ₀ t
    simp only [hread, h, smul_zero] at hs
    rw [e]; exact hs.unique hasSum_zero
  · intro h k
    obtain ⟨ρ, ⟨h0, hρ⟩, -⟩ := exists_unique_evolution H ρ₀
    have h1 : ∀ t : ℝ, 0 ≤ t → b (exp (t • L) ρ₀) = 0 := fun t _ ↦ by
      have e : ρ t = exp (t • L) ρ₀ := by rw [← h0]; exact linear_solution L ρ hρ t
      rw [← e]; exact h ρ hρ h0 t
    rw [← hread]; exact (kernel_silent_iff b L ρ₀).mp h1 k

omit [DecidableEq m] [DecidableEq n] in
/-- A matrix never shows exactly when its own marginal is zero and its source is silent. -/
theorem mem_neverSeen_iff_silent (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (x : Matrix (m × n) (m × n) ℂ) :
    x ∈ neverSeen H ↔ traceEnv x = 0 ∧ x ∈ silentStarts H τ := by
  set Q := irrelevantProj (m := m) τ with hQ
  have hq (y : Matrix (m × n) (m × n) ℂ) (hy : traceEnv y = 0) : Q y = y := by
    simp [hQ, irrelevantProj, hy]
  have hpow (k : ℕ) (h : ∀ j ≤ k, traceEnv ((liouvillian H ^ j) x) = 0) :
      ((Q * liouvillian H * Q) ^ k) x = (liouvillian H ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h0 := h k (Nat.le_succ k)
      have h1 := h (k + 1) le_rfl
      rw [pow_succ_apply'] at h1
      rw [pow_succ_apply', pow_succ_apply', ih fun j hj ↦ h j (hj.trans (Nat.le_succ k))]
      change Q (liouvillian H (Q _)) = _
      rw [hq _ h0, hq _ h1]
  have hsrc (k : ℕ) : sourceReading H τ k x =
      traceEnv (liouvillian H (Q (((Q * liouvillian H * Q) ^ k) (Q x)))) := rfl
  simp only [neverSeen, silentStarts, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h0 : traceEnv x = 0 := h 0
    refine ⟨h0, fun k ↦ ?_⟩
    rw [hsrc, hq x h0, hpow k fun j _ ↦ h j, hq _ (h k)]
    have := h (k + 1)
    rwa [pow_succ_apply'] at this
  · rintro ⟨h0, h⟩ k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => exact h0
      | succ k =>
        have hk := h k
        rw [hsrc, hq x h0, hpow k fun j hj ↦ ih j (Nat.lt_succ_of_le hj),
          hq _ (ih k (Nat.lt_succ_self k))] at hk
        rwa [pow_succ_apply']

omit [DecidableEq m] [DecidableEq n] in
/-- What shows is the marginal together with what the source shows. The number of directions the
source can show is therefore the same for every reference of trace one. -/
theorem finrank_seen (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (hτ : τ.trace = 1) :
    Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H) = Fintype.card m ^ 2 +
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ silentStarts H τ) := by
  let f : Matrix (m × n) (m × n) ℂ →ₗ[ℂ]
      Matrix m m ℂ × (Matrix (m × n) (m × n) ℂ ⧸ silentStarts H τ) :=
    (traceEnv (m := m) (n := n)).prod (silentStarts H τ).mkQ
  have hk : LinearMap.ker f = neverSeen H := by
    ext x
    rw [mem_neverSeen_iff_silent H τ, LinearMap.mem_ker]
    simp [f, Prod.ext_iff]
  have hJ (σ : Matrix m m ℂ) : attachRef τ σ ∈ silentStarts H τ := by
    simp only [silentStarts, Submodule.mem_iInf, LinearMap.mem_ker]
    intro k
    have h0 : irrelevantProj τ (attachRef τ σ) = 0 := by
      simp [irrelevantProj, traceEnv_attachRef τ hτ]
    simp only [sourceReading, LinearMap.comp_apply, mul_apply_eq_comp, h0, map_zero]
  have hs : Function.Surjective f := by
    rintro ⟨σ, y⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    refine ⟨x - attachRef τ (traceEnv x) + attachRef τ σ, Prod.ext ?_ ?_⟩
    · simp [f, traceEnv_attachRef τ hτ]
    · have h1 (σ) : (silentStarts H τ).mkQ (attachRef τ σ) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hJ σ)
      change (silentStarts H τ).mkQ _ = _
      rw [map_add, map_sub, h1, h1]; simp
  rw [← hk, (f.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_prod, Module.finrank_matrix]
  simp [pow_two]

/-- The readings of the source up to `N`, written on matrix units. -/
noncomputable def sourceTable (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (N : ℕ) :
    Matrix (Fin N × (m × m)) ((m × n) × (m × n)) ℂ :=
  Matrix.of fun p y ↦ onUnits (sourceReading H τ p.1) p.2 y

/-- The table of kernel readings factors through the readings of the source. -/
theorem exists_memoryTable_eq_mul (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (hτ : τ.trace = 1) (N : ℕ) : ∃ B, memoryTable H τ N = sourceTable H τ N * B := by
  set Q := irrelevantProj (m := m) τ with hQ
  refine ⟨Matrix.of fun y q ↦ onUnits ((((Q * liouvillian H * Q) ^ (q.1 : ℕ)) ∘ₗ Q ∘ₗ
    liouvillian H ∘ₗ attachRef τ)) y q.2, ?_⟩
  have hqp (k : ℕ) (x) : Q (((Q * liouvillian H * Q) ^ k) (Q x)) =
      ((Q * liouvillian H * Q) ^ k) (Q x) := by
    cases k with
    | zero => exact irrelevantProj_idem τ hτ x
    | succ k => rw [pow_succ_apply']; exact irrelevantProj_idem τ hτ _
  ext p q
  have h : memoryReading H τ (p.1 + q.1) = sourceReading H τ p.1 ∘ₗ
      (((Q * liouvillian H * Q) ^ (q.1 : ℕ)) ∘ₗ Q ∘ₗ liouvillian H ∘ₗ attachRef τ) := by
    refine LinearMap.ext fun σ ↦ ?_
    change traceEnv (liouvillian H (Q (((Q * liouvillian H * Q) ^ ((p.1 : ℕ) + q.1))
      (Q (liouvillian H (attachRef τ σ)))))) = traceEnv (liouvillian H (Q
      (((Q * liouvillian H * Q) ^ (p.1 : ℕ)) (Q (((Q * liouvillian H * Q) ^ (q.1 : ℕ))
      (Q (liouvillian H (attachRef τ σ))))))))
    rw [hqp (q.1 : ℕ), pow_add]; rfl
  rw [memoryTable, Matrix.of_apply, ← onUnits_apply, h, onUnits_comp]
  rfl

/-- Silent starts are read as zero by the source table. -/
theorem sourceTable_mulVec_silent (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (N : ℕ)
    {x : Matrix (m × n) (m × n) ℂ} (hx : x ∈ silentStarts H τ) :
    sourceTable H τ N *ᵥ ⇑((Matrix.stdBasis ℂ (m × n) (m × n)).repr x) = 0 := by
  funext p
  have hx' := (Submodule.mem_iInf _).mp hx p.1
  have h := LinearMap.toMatrix_mulVec_repr (Matrix.stdBasis ℂ (m × n) (m × n))
    (Matrix.stdBasis ℂ m m) (sourceReading H τ p.1) x
  rw [LinearMap.mem_ker.mp hx'] at h
  have h' := congrFun h p.2
  rw [map_zero] at h'
  exact h'

/-- A matrix that kills a subspace has rank at most the dimension of the quotient by it. -/
theorem rank_le_finrank_quotient {V : Type*} [AddCommGroup V] [Module ℂ V] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℂ V) (A : Matrix ι κ ℂ)
    (S : Submodule ℂ V) (h : ∀ x ∈ S, A *ᵥ ⇑(e.repr x) = 0) :
    A.rank ≤ Module.finrank ℂ (V ⧸ S) := by
  have : Module.Finite ℂ V := Module.Finite.of_basis e
  let f : V →ₗ[ℂ] ι → ℂ := A.mulVecLin ∘ₗ (e.equivFun : V →ₗ[ℂ] κ → ℂ)
  have hf : S ≤ LinearMap.ker f := fun x hx ↦ h x hx
  have hr : LinearMap.range (S.liftQ f hf) = LinearMap.range A.mulVecLin := by
    rw [Submodule.range_liftQ, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ ι) (Pi.basisFun ℂ κ),
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply', ← hr]
  exact LinearMap.finrank_range_le _

/-- **No reference shows more than is there.** For every `H`, every reference `τ` of trace one and
every table size, the rank of the table of kernel readings, plus the number of visible matrix
entries, is at most the number of directions of the joint matrix that ever show. -/
theorem rank_memoryTable_le (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (hτ : τ.trace = 1)
    (N : ℕ) : (memoryTable H τ N).rank + Fintype.card m ^ 2 ≤
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H) := by
  rw [finrank_seen H τ hτ, add_comm]
  obtain ⟨B, hB⟩ := exists_memoryTable_eq_mul H τ hτ N
  rw [hB]
  exact Nat.add_le_add_left ((Matrix.rank_mul_le_left _ B).trans (rank_le_finrank_quotient
    (Matrix.stdBasis ℂ (m × n) (m × n)) _ _ fun x hx ↦ sourceTable_mulVec_silent H τ N hx)) _

/-- **The evenly mixed reference shows all of it.** For Hermitian `H` the bound of
`rank_memoryTable_le` is reached by the evenly mixed reference: the rank counts every hidden direction
that ever shows, correlations included, and the marginal supplies the other `|m|²`. -/
theorem rank_memoryTable_mixed_eq [Nonempty n] (H : Matrix (m × n) (m × n) ℂ)
    (hH : H.IsHermitian) :
    (memoryTable H (mixed n) (Fintype.card ((m × n) × (m × n)))).rank + Fintype.card m ^ 2 =
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hτ : (mixed n).trace = 1 := by
    rw [mixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hn]
  rw [rank_memoryTable_mixed H hH, finrank_seen H (mixed n) hτ, add_comm]

section Generic

/-- A matrix whose entries are polynomials in one parameter. -/
def IsPolyFamily {ι κ : Type*} (M : ℂ → Matrix ι κ ℂ) : Prop :=
  ∃ P : Matrix ι κ (Polynomial ℂ), ∀ s, M s = P.map (Polynomial.eval s)

theorem IsPolyFamily.const {ι κ : Type*} (A : Matrix ι κ ℂ) : IsPolyFamily fun _ ↦ A :=
  ⟨A.map Polynomial.C, fun s ↦ by ext i j; simp⟩

theorem IsPolyFamily.mul {ι κ μ : Type*} [Fintype κ] {M : ℂ → Matrix ι κ ℂ}
    {K : ℂ → Matrix κ μ ℂ} (hM : IsPolyFamily M) (hK : IsPolyFamily K) :
    IsPolyFamily fun s ↦ M s * K s := by
  obtain ⟨P, hP⟩ := hM
  obtain ⟨R, hR⟩ := hK
  refine ⟨P * R, fun s ↦ ?_⟩
  ext i j
  have h : M s * K s = (P * R).map (Polynomial.evalRingHom s) := by
    rw [hP, hR, Matrix.map_mul]; rfl
  exact congrFun (congrFun h i) j

theorem IsPolyFamily.sub {ι κ : Type*} {M K : ℂ → Matrix ι κ ℂ} (hM : IsPolyFamily M)
    (hK : IsPolyFamily K) : IsPolyFamily fun s ↦ M s - K s := by
  obtain ⟨P, hP⟩ := hM
  obtain ⟨R, hR⟩ := hK
  exact ⟨P - R, fun s ↦ by ext i j; simp [hP, hR]⟩

theorem IsPolyFamily.affine {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    IsPolyFamily fun s ↦ A + s • B :=
  ⟨A.map Polynomial.C + Matrix.of fun i j ↦ Polynomial.X * Polynomial.C (B i j),
    fun s ↦ by ext i j; simp; ring⟩

theorem IsPolyFamily.pow {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    (hM : IsPolyFamily M) (k : ℕ) : IsPolyFamily fun s ↦ M s ^ k := by
  induction k with
  | zero => simpa using IsPolyFamily.const (1 : Matrix ι ι ℂ)
  | succ k ih => simpa only [pow_succ] using ih.mul hM

/-- A matrix of rank `r` is cut down to the identity of size `r` by matrices on both sides. -/
theorem exists_mul_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ ℂ) :
    ∃ (X : Matrix (Fin A.rank) ι ℂ) (Y : Matrix κ (Fin A.rank) ℂ), X * A * Y = 1 := by
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = A.rank := by
    rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ ι) (Pi.basisFun ℂ κ),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  generalize A.rank = r at hr
  let f := A.mulVecLin
  let e : (Fin r → ℂ) ≃ₗ[ℂ] LinearMap.range f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hr]; simp)
  obtain ⟨g, hg⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨k, hk⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  refine ⟨LinearMap.toMatrix' ((e.symm : _ →ₗ[ℂ] _) ∘ₗ g),
    LinearMap.toMatrix' (k ∘ₗ (e : _ →ₗ[ℂ] _)), ?_⟩
  have hf : A = LinearMap.toMatrix' f := (Matrix.toMatrix'_mulVecLin A).symm
  rw [hf, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  have h1 : f (k (e x)) = (e x : ι → ℂ) := congrArg Subtype.val (LinearMap.congr_fun hk (e x))
  have h2 : g (e x : ι → ℂ) = e x := LinearMap.congr_fun hg (e x)
  change e.symm (g (f (k (e x)))) = x
  rw [h1, h2, LinearEquiv.symm_apply_apply]

/-- Along a polynomial family the rank is at least its value at `0`, except at finitely many
parameters. -/
theorem IsPolyFamily.finite_rank_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {M : ℂ → Matrix ι κ ℂ} (hM : IsPolyFamily M) :
    {s : ℂ | (M s).rank < (M 0).rank}.Finite := by
  obtain ⟨X, Y, hXY⟩ := exists_mul_mul_eq_one (M 0)
  obtain ⟨P, hP⟩ := ((IsPolyFamily.const X).mul hM).mul (IsPolyFamily.const Y)
  have hdet (s : ℂ) : (X * M s * Y).det = P.det.eval s := by
    have h : P.map (Polynomial.eval s) = (Polynomial.evalRingHom s).mapMatrix P := rfl
    have h' : X * M s * Y = P.map (Polynomial.eval s) := hP s
    rw [h', h, ← RingHom.map_det]; rfl
  have hne : P.det ≠ 0 := by
    intro h
    have := hdet 0
    rw [hXY, det_one, h, Polynomial.eval_zero] at this
    exact one_ne_zero this
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun s hs ↦ ?_
  by_contra hroot
  have hu : IsUnit (X * M s * Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]; exact hroot
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  have h2 := (Matrix.rank_mul_le_left (X * M s) Y).trans (Matrix.rank_mul_le_right X (M s))
  have h3 : (M s).rank < (M 0).rank := hs
  omega

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem attachRef_affine (α β : Matrix n n ℂ) (s : ℂ) :
    attachRef (m := m) (α + s • β) = attachRef α + s • attachRef β := by
  refine LinearMap.ext fun σ ↦ ?_
  ext i j
  simp [attachRef, mul_add, mul_left_comm]

theorem isPolyFamily_memoryTable (H : Matrix (m × n) (m × n) ℂ) (α β : Matrix n n ℂ) (N : ℕ) :
    IsPolyFamily fun s : ℂ ↦ memoryTable (m := m) H (α + s • β) N := by
  have hJ : IsPolyFamily fun s : ℂ ↦ onUnits (attachRef (m := m) (α + s • β)) := by
    have e : (fun s : ℂ ↦ onUnits (attachRef (m := m) (α + s • β))) =
        fun s : ℂ ↦ onUnits (attachRef (m := m) α) + s • onUnits (attachRef (m := m) β) := by
      funext s; rw [attachRef_affine, onUnits, map_add, map_smul]
    rw [e]; exact .affine _ _
  have hQ : IsPolyFamily fun s : ℂ ↦ onUnits (irrelevantProj (m := m) (α + s • β)) := by
    have e : (fun s : ℂ ↦ onUnits (irrelevantProj (m := m) (α + s • β))) = fun s : ℂ ↦
        1 - onUnits (attachRef (m := m) (α + s • β)) * onUnits (traceEnv (m := m) (n := n)) := by
      funext s
      rw [← onUnits_comp, irrelevantProj, onUnits, map_sub]
      congr 1
      exact LinearMap.toMatrix_one _
    rw [e]; exact (IsPolyFamily.const _).sub (hJ.mul (.const _))
  have hk (k : ℕ) : IsPolyFamily fun s : ℂ ↦ onUnits (memoryReading (m := m) H (α + s • β) k) := by
    have e : (fun s : ℂ ↦ onUnits (memoryReading (m := m) H (α + s • β) k)) = fun s : ℂ ↦
        onUnits (traceEnv (m := m) (n := n)) * (onUnits (liouvillian H) *
          onUnits (irrelevantProj (m := m) (α + s • β)) *
          (onUnits (irrelevantProj (m := m) (α + s • β)) * onUnits (liouvillian H) *
            onUnits (irrelevantProj (m := m) (α + s • β))) ^ k *
          onUnits (irrelevantProj (m := m) (α + s • β))) *
        (onUnits (liouvillian H) * onUnits (attachRef (m := m) (α + s • β))) := by
      funext s
      simp only [← onUnits_comp, ← onUnits_pow]
      rfl
    rw [e]
    exact ((IsPolyFamily.const _).mul ((((IsPolyFamily.const _).mul hQ).mul
      (((hQ.mul (.const _)).mul hQ).pow k)).mul hQ)).mul ((IsPolyFamily.const _).mul hJ)
  choose P hP using hk
  refine ⟨Matrix.of fun p q ↦ P (p.1 + q.1) p.2 q.2, fun s ↦ ?_⟩
  ext p q
  change memoryTable (m := m) H (α + s • β) N p q = _
  rw [memoryTable, Matrix.of_apply, ← onUnits_apply]
  exact congrFun (congrFun (hP (p.1 + q.1) s) p.2) q.2

/-- **On every line through the evenly mixed one, almost all references show all of it.** Let `H` be
Hermitian and let `τ` be any reference of trace one. The kernel of the reference `(1 − s) · mixed + s · τ`
shows every direction that ever shows, except for finitely many `s`. -/
theorem finite_references_that_undercount [Nonempty n] (H : Matrix (m × n) (m × n) ℂ)
    (hH : H.IsHermitian) (τ : Matrix n n ℂ) (hτ : τ.trace = 1) :
    {s : ℂ | (memoryTable H ((1 - s) • mixed n + s • τ)
        (Fintype.card ((m × n) × (m × n)))).rank + Fintype.card m ^ 2 ≠
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H)}.Finite := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (mixed n).trace = 1 := by
    rw [mixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hn]
  have e (s : ℂ) : (1 - s) • mixed n + s • τ = mixed n + s • (τ - mixed n) := by module
  have hfin := (isPolyFamily_memoryTable (m := m) H (mixed n) (τ - mixed n)
    (Fintype.card ((m × n) × (m × n)))).finite_rank_lt
  refine hfin.subset fun s hs ↦ ?_
  have hs' : _ ≠ _ := hs
  have ht : ((1 - s) • mixed n + s • τ).trace = 1 := by
    rw [trace_add, trace_smul, trace_smul, hm, hτ]; simp
  have h1 := rank_memoryTable_le H _ ht (Fintype.card ((m × n) × (m × n)))
  have h2 := rank_memoryTable_mixed_eq H hH
  rw [e] at hs' h1
  change (memoryTable H (mixed n + s • (τ - mixed n)) _).rank <
    (memoryTable H (mixed n + (0 : ℂ) • (τ - mixed n)) _).rank
  rw [zero_smul, add_zero]
  omega

/-- **The count is the least number of hidden coordinates.** Let `H` be Hermitian with the evenly
mixed reference. If `r` hidden coordinates with a time-independent linear motion `d`, written by `c`
and read by `b`, have the same readings `b dᵏ c` as the memory kernel, then `r + |m|²` is at least the
number of directions that ever show. For every reference of trace one a model exists whose number
`r` of hidden coordinates satisfies `r + |m|² =` that number of directions. -/
theorem least_hidden_coordinates [Nonempty n] (H : Matrix (m × n) (m × n) ℂ) (hH : H.IsHermitian) :
    (∀ (r : ℕ) (b : (Fin r → ℂ) →ₗ[ℂ] Matrix m m ℂ) (d : Module.End ℂ (Fin r → ℂ))
      (c : Matrix m m ℂ →ₗ[ℂ] Fin r → ℂ),
      (∀ k, memoryReading H (mixed n) k = b ∘ₗ (d ^ k) ∘ₗ c) →
        Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H) ≤ r + Fintype.card m ^ 2) ∧
    ∀ τ : Matrix n n ℂ, τ.trace = 1 → ∃ (r : ℕ) (b : (Fin r → ℂ) →ₗ[ℂ] Matrix m m ℂ)
      (d : Module.End ℂ (Fin r → ℂ)) (c : Matrix m m ℂ →ₗ[ℂ] Fin r → ℂ),
      (∀ k, memoryReading H τ k = b ∘ₗ (d ^ k) ∘ₗ c) ∧
        Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ neverSeen H) = r + Fintype.card m ^ 2 := by
  constructor
  · intro r b d c h
    rw [← rank_memoryTable_mixed_eq H hH]
    refine Nat.add_le_add_right ?_ _
    let B := LinearMap.toMatrix (Pi.basisFun ℂ (Fin r)) (Matrix.stdBasis ℂ m m)
    let C := LinearMap.toMatrix (Matrix.stdBasis ℂ m m) (Pi.basisFun ℂ (Fin r))
    have hT : memoryTable H (mixed n) (Fintype.card ((m × n) × (m × n))) =
        (Matrix.of fun p i ↦ B (b ∘ₗ d ^ (p.1 : ℕ)) p.2 i) *
          (Matrix.of fun i q ↦ C ((d ^ (q.1 : ℕ)) ∘ₗ c) i q.2) := by
      ext p q
      have e : memoryReading H (mixed n) (p.1 + q.1) =
          (b ∘ₗ d ^ (p.1 : ℕ)) ∘ₗ ((d ^ (q.1 : ℕ)) ∘ₗ c) := by
        rw [h, pow_add]; rfl
      rw [memoryTable, Matrix.of_apply, ← onUnits_apply, e, onUnits,
        LinearMap.toMatrix_comp _ (Pi.basisFun ℂ (Fin r))]
      rfl
    rw [hT]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans (by simp))
  · intro τ hτ
    set Q := irrelevantProj (m := m) τ with hQ
    set D := Q * liouvillian H * Q with hD
    let S := silentStarts H τ
    have hi (x) : Q (Q x) = Q x := irrelevantProj_idem τ hτ x
    have hqp (k : ℕ) (x) : Q ((D ^ k) (Q x)) = (D ^ k) (Q x) := by
      cases k with
      | zero => exact hi x
      | succ k => rw [pow_succ_apply']; exact hi _
    have hsrc (k : ℕ) (x) : sourceReading H τ k x =
        traceEnv (liouvillian H (Q ((D ^ k) (Q x)))) := rfl
    have hmem (x) : x ∈ S ↔ ∀ k, sourceReading H τ k x = 0 := by
      simp only [S, silentStarts, Submodule.mem_iInf, LinearMap.mem_ker]
    have hb : S ≤ LinearMap.ker (traceEnv ∘ₗ liouvillian H ∘ₗ Q) := fun x hx ↦ by
      have := (hmem x).mp hx 0
      rw [hsrc] at this
      change traceEnv (liouvillian H (Q x)) = 0
      rw [← hi x]; exact this
    have hd : S ≤ S.comap D := fun x hx ↦ (hmem _).mpr fun k ↦ by
      have := (hmem x).mp hx (k + 1)
      rw [hsrc, pow_succ] at this
      rw [hsrc]
      have e : (D ^ k) (Q (D x)) = (D ^ k) (D (Q x)) := by
        change (D ^ k) (Q (Q (liouvillian H (Q x)))) = (D ^ k) (Q (liouvillian H (Q (Q x))))
        rw [hi, hi]
      rw [e]; exact this
    let b' := S.liftQ _ hb
    let d' : Module.End ℂ (_ ⧸ S) := S.mapQ S D hd
    let c' := S.mkQ ∘ₗ Q ∘ₗ liouvillian H ∘ₗ attachRef τ
    have hdk (k : ℕ) (x) : (d' ^ k) (S.mkQ x) = S.mkQ ((D ^ k) x) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ_apply', pow_succ_apply', ih]; rfl
    let e := (Module.finBasis ℂ (Matrix (m × n) (m × n) ℂ ⧸ S)).equivFun
    refine ⟨Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ S), b' ∘ₗ (e.symm : _ →ₗ[ℂ] _), (e : _ →ₗ[ℂ] _) ∘ₗ d' ∘ₗ (e.symm : _ →ₗ[ℂ] _),
      (e : _ →ₗ[ℂ] _) ∘ₗ c', fun k ↦ LinearMap.ext fun σ ↦ ?_, ?_⟩
    · have hek (x) : (((e : _ →ₗ[ℂ] _) ∘ₗ d' ∘ₗ (e.symm : _ →ₗ[ℂ] _) :
          Module.End ℂ (Fin _ → ℂ)) ^ k) (e x) = e ((d' ^ k) x) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ_apply', pow_succ_apply', ih]
          simp
      change traceEnv (liouvillian H (Q ((D ^ k) (Q (liouvillian H (attachRef τ σ)))))) =
        b' (e.symm (_ : Fin _ → ℂ))
      refine Eq.trans ?_ (congrArg (fun y ↦ b' (e.symm y)) (hek (c' σ))).symm
      rw [LinearEquiv.symm_apply_apply]
      change _ = b' ((d' ^ k) (S.mkQ _))
      rw [hdk]
      rfl
    · rw [finrank_seen H τ hτ, add_comm]
end Generic
end Count

end HiddenState
