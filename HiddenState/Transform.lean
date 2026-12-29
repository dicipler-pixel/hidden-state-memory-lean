/-
Jeromie Beasley. Released under the MIT licence (file LICENSE).
-/
module

public import HiddenState.Elimination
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
# The transformed memory equation
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace MeasureTheory

section Transform
open Set Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem norm_exp_le_exp_norm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormOneClass A] (x : A) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hs' : Summable fun n : ℕ ↦ ‖x‖ ^ n / (n.factorial : ℝ) := Real.summable_pow_div_factorial _
  rw [congrFun (exp_eq_tsum ℝ (𝔸 := A)) x, Real.exp_eq_exp_ℝ, congrFun (exp_eq_tsum_div (𝔸 := ℝ)) ‖x‖]
  refine tsum_of_norm_bounded hs'.hasSum fun n ↦ ?_
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le x n

theorem integrableOn_exp_neg {r : ℝ} (hr : r < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (r * t)) (Ioi 0) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t) / r) (Real.exp (r * t)) t := by
    have h := (((hasDerivAt_id t).const_mul r).exp).div_const r
    refine h.congr_deriv ?_
    simp [hr.ne]
  have hl : Tendsto (fun t : ℝ ↦ Real.exp (r * t) / r) atTop (𝓝 (0 / r)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)).div_const r
  exact integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hd t) (fun t _ ↦ (Real.exp_pos _).le) hl

/-- The Laplace integral of a solution of `w′ = G w` converges and solves `(z − G) ŵ = w(0)`. -/
theorem laplace_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (G : W →L[ℂ] W) (w : ℝ → W) (hw : ∀ t, HasDerivAt w (G (w t)) t) {z : ℂ} (hz : ‖G‖ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • w t) (Ioi 0) ∧
      z • (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • w t) -
        G (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • w t) = w 0 := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s ↦ (hw s).continuousAt
  let D := G.restrictScalars ℝ
  have hsol (t : ℝ) : w t = exp (t • D) (w 0) := linear_solution D w hw t
  have hbd (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ Real.exp (‖G‖ * t) * ‖w 0‖ := by
    rcases subsingleton_or_nontrivial W with _ | _
    · rw [Subsingleton.elim (w t) 0, norm_zero]; positivity
    · let +nondep : NormedAlgebra ℚ (W →L[ℝ] W) := .restrictScalars ℚ ℝ _
      rw [hsol t]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (norm_exp_le_exp_norm (t • D)).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]
      exact le_of_eq (by simp [D])
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖Complex.exp (-z * t) • w t‖ ≤ ‖w 0‖ * Real.exp ((‖G‖ - z.re) * t) := by
    rw [norm_smul, Complex.norm_exp]
    have : (-z * (t : ℂ)).re = -(z.re * t) := by simp
    rw [this]
    calc _ ≤ Real.exp (-(z.re * t)) * (Real.exp (‖G‖ * t) * ‖w 0‖) := by gcongr; exact hbd t ht
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
  have hneg : ‖G‖ - z.re < 0 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • w t) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg hneg).const_mul ‖w 0‖)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnorm t (le_of_lt ht)
  refine ⟨hint, ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * t) • w t)
      ((G - z • ContinuousLinearMap.id ℂ W) (Complex.exp (-z * t) • w t)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * t)) (Complex.exp (-z * t) * -z) t := by
      have := ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp.comp_ofReal
      simpa using this
    refine (h1.smul (hw t)).congr_deriv ?_
    simp only [sub_apply, map_smul, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    module
  have hlim : Tendsto (fun t : ℝ ↦ Complex.exp (-z * t) • w t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono hnorm) ?_
    have h2 : Tendsto (fun t : ℝ ↦ (‖G‖ - z.re) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hneg
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul ‖w 0‖
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t)
    (((G - z • ContinuousLinearMap.id ℂ W)).integrable_comp hint) hlim
  rw [ContinuousLinearMap.integral_comp_comm _ hint] at hI
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hI
  have := congrArg Neg.neg hI
  simpa using this

/-- **The transformed equation.** For `Re z > ‖G‖`, `G` the block operator, the Laplace integrals
converge, `z − d` is invertible and `(z − a − b (z − d)⁻¹ c) x̂(z) = x(0) + b (z − d)⁻¹ y(0)`. -/
theorem transformed_trajectory_equation
    (a : U →L[ℂ] U) (b : V →L[ℂ] U) (c : U →L[ℂ] V) (d : V →L[ℂ] V)
    (x : ℝ → U) (y : ℝ → V)
    (hx : ∀ t, HasDerivAt x (a (x t) + b (y t)) t)
    (hy : ∀ t, HasDerivAt y (c (x t) + d (y t)) t)
    {z : ℂ} (hz : ‖(a.coprod b).prod (c.coprod d)‖ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • x t) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • y t) (Ioi 0) ∧
    IsUnit (algebraMap ℂ (V →L[ℂ] V) z - d) ∧
      (z • ContinuousLinearMap.id ℂ U - a - b.comp ((resolvent d z).comp c))
          (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • x t) =
        x 0 + b (resolvent d z (y 0)) := by
  obtain ⟨hi, he⟩ := laplace_deriv ((a.coprod b).prod (c.coprod d)) (fun t ↦ (x t, y t))
    (fun t ↦ (hx t).prodMk (hy t)) hz
  have hix : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • x t) (Ioi 0) :=
    (ContinuousLinearMap.fst ℂ U V).integrable_comp hi
  have hiy : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • y t) (Ioi 0) :=
    (ContinuousLinearMap.snd ℂ U V).integrable_comp hi
  have hpair : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • (x t, y t)) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • x t,
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • y t) := integral_pair hix hiy
  rw [hpair] at he
  set X := ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • x t
  set Y := ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • y t
  have h1 : z • X - (a X + b Y) = x 0 := congrArg Prod.fst he
  have h2 : z • Y - (c X + d Y) = y 0 := congrArg Prod.snd he
  have hdG : ‖d‖ ≤ ‖(a.coprod b).prod (c.coprod d)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h := ((a.coprod b).prod (c.coprod d)).le_opNorm ((0 : U), v)
    have h' : ‖d v‖ ≤ ‖((a.coprod b).prod (c.coprod d)) ((0 : U), v)‖ := by
      simpa using norm_snd_le (((a.coprod b).prod (c.coprod d)) ((0 : U), v))
    simpa [Prod.norm_def] using h'.trans h
  have hu : IsUnit (algebraMap ℂ (V →L[ℂ] V) z - d) := by
    rcases subsingleton_or_nontrivial V with _ | _
    · exact isUnit_of_subsingleton _
    · exact mem_resolventSet_of_norm_lt
        ((hdG.trans_lt hz).trans_le (Complex.re_le_norm z))
  refine ⟨hix, hiy, hu, ?_⟩
  have hr : resolvent d z * (algebraMap ℂ (V →L[ℂ] V) z - d) = 1 := Ring.inverse_mul_cancel _ hu
  have hY : Y = resolvent d z (y 0) + resolvent d z (c X) := by
    have h3 : (algebraMap ℂ (V →L[ℂ] V) z - d) Y = y 0 + c X := by
      rw [← h2, sub_apply, ContinuousLinearMap.algebraMap_apply]; abel
    have h4 := congrArg (fun A : V →L[ℂ] V ↦ A Y) hr
    change resolvent d z ((algebraMap ℂ (V →L[ℂ] V) z - d) Y) = Y at h4
    rw [← h4, h3, map_add]
  rw [← h1]
  conv_rhs => rw [hY]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_add]
  abel
end Transform

end HiddenState
