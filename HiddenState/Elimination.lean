/-
Jeromie Beasley. Released under the MIT licence (file LICENSE).
-/
module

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
# Eliminating a hidden block, in steps and in continuous time
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace MeasureTheory

section Discrete
open scoped BigOperators
variable {R X Y : Type*} [Semiring R]
  [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]

/-- The hidden propagation from the visible state at time j to time n. -/
def hiddenHistory (c : X →ₗ[R] Y) (d : Module.End R Y) (x : ℕ → X) (n : ℕ) : Y :=
  ∑ j ∈ Finset.range n, (d ^ (n - 1 - j)) (c (x j))

/-- The kernel at lag k, where k counts steps spent inside the hidden sector. -/
def memoryKernel (b : Y →ₗ[R] X) (c : X →ₗ[R] Y) (d : Module.End R Y) (k : ℕ) :
    Module.End R X :=
  b.comp ((d ^ k).comp c)

/-- The visible forcing carried by the initial hidden state. -/
def initialSource (b : Y →ₗ[R] X) (d : Module.End R Y) (y₀ : Y) (n : ℕ) : X :=
  b ((d ^ n) y₀)

theorem hidden_variation_of_constants
    (c : X →ₗ[R] Y) (d : Module.End R Y) (x : ℕ → X) (y : ℕ → Y)
    (hy : ∀ n, y (n + 1) = c (x n) + d (y n)) (n : ℕ) :
    y n = (d ^ n) (y 0) + hiddenHistory c d x n := by
  induction n with
  | zero => simp [hiddenHistory]
  | succ n ih =>
    rw [hy, ih, map_add, hiddenHistory, hiddenHistory, map_sum, Finset.sum_range_succ]
    have hpower : d ((d ^ n) (y 0)) = (d ^ (n + 1)) (y 0) := by
      rw [pow_succ', mul_apply_eq_comp]
    have hsum :
        (∑ j ∈ Finset.range n, d ((d ^ (n - 1 - j)) (c (x j)))) =
          ∑ j ∈ Finset.range n, (d ^ (n + 1 - 1 - j)) (c (x j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle := Finset.mem_range.mp hj
      have he : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [he, pow_succ', mul_apply_eq_comp]
    rw [hpower, hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
    ac_rfl

/-- Exact discrete elimination of the hidden block. -/
theorem visible_memory_equation
    (a : Module.End R X) (b : Y →ₗ[R] X) (c : X →ₗ[R] Y) (d : Module.End R Y)
    (x : ℕ → X) (y : ℕ → Y)
    (hx : ∀ n, x (n + 1) = a (x n) + b (y n))
    (hy : ∀ n, y (n + 1) = c (x n) + d (y n)) (n : ℕ) :
    x (n + 1) = a (x n) + initialSource b d (y 0) n +
      ∑ j ∈ Finset.range n, memoryKernel b c d (n - 1 - j) (x j) := by
  rw [hx, hidden_variation_of_constants c d x y hy n, hiddenHistory, map_add, map_sum]
  simp only [initialSource, memoryKernel, LinearMap.comp_apply, add_assoc]

theorem source_zero (b : Y →ₗ[R] X) (d : Module.End R Y) (n : ℕ) :
    initialSource b d 0 n = 0 := by
  simp [initialSource]

theorem kernel_zero_lag (b : Y →ₗ[R] X) (c : X →ₗ[R] Y) (d : Module.End R Y) :
    memoryKernel b c d 0 = b.comp c := by
  ext x
  simp [memoryKernel]

/-- Equal initial visible states give the same visible history exactly when the two
initial hidden sources agree at every step. -/
theorem visible_history_eq_iff_source_eq
    (a : Module.End R X) (b : Y →ₗ[R] X) (c : X →ₗ[R] Y) (d : Module.End R Y)
    (x x' : ℕ → X) (y y' : ℕ → Y) (h0 : x 0 = x' 0)
    (hx : ∀ n, x (n + 1) = a (x n) + b (y n))
    (hy : ∀ n, y (n + 1) = c (x n) + d (y n))
    (hx' : ∀ n, x' (n + 1) = a (x' n) + b (y' n))
    (hy' : ∀ n, y' (n + 1) = c (x' n) + d (y' n))
    [IsCancelAdd X] :
    (∀ n, x n = x' n) ↔ ∀ n, initialSource b d (y 0) n = initialSource b d (y' 0) n := by
  constructor
  · intro hall n
    have h := hall (n + 1)
    rw [visible_memory_equation a b c d x y hx hy,
      visible_memory_equation a b c d x' y' hx' hy'] at h
    simp only [hall] at h
    exact add_left_cancel (add_right_cancel h)
  · intro hs n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        rw [visible_memory_equation a b c d x y hx hy,
          visible_memory_equation a b c d x' y' hx' hy', hs, ih n (Nat.lt_succ_self n)]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih j (Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self n))]

end Discrete

/-- The hidden source vanishes at every step as soon as it vanishes at the first `dim Y`. -/
theorem source_eq_zero_iff_lt_finrank {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (b : Y →ₗ[K] X) (d : Module.End K Y) (y : Y) :
    (∀ k, b ((d ^ k) y) = 0) ↔ ∀ k < Module.finrank K Y, b ((d ^ k) y) = 0 := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Module.finrank K Y) with h0 | hpos
  · have := Module.finrank_zero_iff.mp h0
    rw [Subsingleton.elim ((d ^ k) y) 0, map_zero]
  · have hm := d.charpoly_monic
    have hroot : Polynomial.aeval d d.charpoly = 0 := d.aeval_self_charpoly
    have hdeg : ((Polynomial.X ^ k : Polynomial K) %ₘ d.charpoly).natDegree < Module.finrank K Y := by
      have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hm (by
        intro h1; have := d.charpoly_natDegree; rw [h1] at this; simp at this; omega)
      rwa [d.charpoly_natDegree] at this
    have hk : d ^ k = Polynomial.aeval d ((Polynomial.X ^ k : Polynomial K) %ₘ d.charpoly) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root hroot]; simp
    rw [hk, Polynomial.aeval_eq_sum_range' hdeg, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [LinearMap.smul_apply, map_smul, h i (Finset.mem_range.mp hi), smul_zero]

section Continuous
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Variation of constants.** The hidden state from its initial value and the visible past. -/
theorem hidden_continuous_elimination (c : U →L[ℝ] V) (d : V →L[ℝ] V)
    (x : ℝ → U) (y : ℝ → V) (hx : Continuous x)
    (hy : ∀ t, HasDerivAt y (c (x t) + d (y t)) t) (t : ℝ) :
    y t = exp (t • d) (y 0) + ∫ s in (0 : ℝ)..t, exp ((t - s) • d) (c (x s)) := by
  have hexp : Continuous fun s : ℝ ↦ exp (s • d) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_exp_smul_const d s).continuousAt
  have hadd (r s : ℝ) (z : V) : exp (r • d) (exp (s • d) z) = exp ((r + s) • d) z := by
    let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
    rw [add_smul, exp_add_of_commute (((Commute.refl d).smul_left r).smul_right s)]
    rfl
  let g : ℝ → V := fun s ↦ exp ((-s) • d) (c (x s))
  have hg : Continuous g := (hexp.comp continuous_neg).clm_apply (c.continuous.comp hx)
  have hw (s : ℝ) : HasDerivAt (fun r ↦ exp ((-r) • d) (y r)) (g s) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ exp ((-r) • d)) (-(exp ((-s) • d) * d)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const d (-s)).scomp s (hasDerivAt_neg s)
    have h := h1.clm_apply (hy s)
    convert h using 1
    simp [g, map_add]
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw s)
    (hg.intervalIntegrable 0 t)
  have hyt : y t = exp (t • d) (exp ((-t) • d) (y t)) := by rw [hadd]; simp
  have hs : exp ((-t) • d) (y t) = y 0 + ∫ s in (0 : ℝ)..t, g s := by rw [hF]; simp
  rw [hyt, hs, map_add, ← (exp (t • d)).intervalIntegral_comp_comm (hg.intervalIntegrable 0 t)]
  simp only [g, hadd, sub_eq_add_neg]

/-- A solution of `y′ = d y` is `exp(t d) y(0)`. -/
theorem linear_solution (d : V →L[ℝ] V) (y : ℝ → V) (hy : ∀ t, HasDerivAt y (d (y t)) t) (t : ℝ) :
    y t = exp (t • d) (y 0) := by
  simpa using hidden_continuous_elimination (0 : ℝ →L[ℝ] V) d (fun _ ↦ 0) y
    continuous_const (fun s ↦ by simpa using hy s) t

/-- **The visible memory equation** for a bounded two-block system on real Banach spaces. -/
theorem visible_continuous_memory_equation [CompleteSpace U]
    (a : U →L[ℝ] U) (b : V →L[ℝ] U) (c : U →L[ℝ] V) (d : V →L[ℝ] V)
    (x : ℝ → U) (y : ℝ → V)
    (hx : ∀ t, HasDerivAt x (a (x t) + b (y t)) t)
    (hy : ∀ t, HasDerivAt y (c (x t) + d (y t)) t) (t : ℝ) :
    HasDerivAt x
      (a (x t) + b (exp (t • d) (y 0)) +
        ∫ s in (0 : ℝ)..t, b (exp ((t - s) • d) (c (x s)))) t := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun s ↦ (hx s).continuousAt
  have hexp : Continuous fun s : ℝ ↦ exp (s • d) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_exp_smul_const d s).continuousAt
  have hc : Continuous (fun s : ℝ ↦ exp ((t - s) • d) (c (x s))) :=
    (hexp.comp (continuous_const.sub continuous_id)).clm_apply (c.continuous.comp hxc)
  have h := hx t
  rwa [hidden_continuous_elimination c d x y hxc hy t, map_add,
    ← b.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t), ← add_assoc] at h
end Continuous

end HiddenState
