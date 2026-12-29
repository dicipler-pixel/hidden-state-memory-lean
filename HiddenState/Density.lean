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
# The memory equation of a visible marginal, and a two-qubit example
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace MeasureTheory

section Density
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The partial trace over the environment `n`: `(traceEnv A) i j = ∑ k, A (i, k) (j, k)`. -/
def traceEnv : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun A := Matrix.of fun i j ↦ ∑ k, A (i, k) (j, k)
  map_add' A B := by ext; simp [Finset.sum_add_distrib]
  map_smul' c A := by ext; simp [Finset.mul_sum]

/-- Attach a fixed reference environment matrix `τ` to a visible matrix `σ`: `σ ⊗ τ`. -/
def attachRef (τ : Matrix n n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun σ := σ ⊗ₖ τ
  map_add' σ σ' := add_kronecker σ σ' τ
  map_smul' c σ := smul_kronecker c σ τ

/-- The hidden part of a joint matrix relative to `τ`: `A ↦ A − (traceEnv A) ⊗ τ`. -/
def irrelevantProj (τ : Matrix n n ℂ) : Module.End ℂ (Matrix (m × n) (m × n) ℂ) :=
  1 - (attachRef τ).comp traceEnv

/-- The generator `ρ ↦ −i[H, ρ]` (units with `ℏ = 1`), for any matrix `H`. -/
def liouvillian (H : Matrix (m × n) (m × n) ℂ) : Module.End ℂ (Matrix (m × n) (m × n) ℂ) :=
  -Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)

/-- A complex-linear map between finite-dimensional spaces as a continuous real-linear map, so
that it can be used with derivatives in real time. -/
noncomputable def realCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E →ₗ[ℂ] F) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (f.restrictScalars ℝ)

/-- The memory kernel of `density_memory_equation` at lag `t`: `R L Q exp(t QLQ) Q L J`. -/
noncomputable def visibleKernel (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (t : ℝ)
    (σ : Matrix m m ℂ) : Matrix m m ℂ :=
  let L := realCLM (liouvillian H)
  let Q := realCLM (irrelevantProj (m := m) τ)
  traceEnv (L (Q (exp (t • (Q ∘L L ∘L Q)) (Q (L (attachRef τ σ))))))

/-- The hidden source of `density_memory_equation` at time `t`, for the initial matrix `ρ₀`:
`R L Q exp(t QLQ) Q ρ₀`. -/
noncomputable def hiddenSource (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (t : ℝ)
    (ρ₀ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  let L := realCLM (liouvillian H)
  let Q := realCLM (irrelevantProj (m := m) τ)
  traceEnv (L (Q (exp (t • (Q ∘L L ∘L Q)) (Q ρ₀))))

/-- The `k`-th reading of the source: `R L Q (QLQ)ᵏ Q`. -/
def sourceReading (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (k : ℕ) :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ :=
  let L := liouvillian H
  let Q := irrelevantProj (m := m) τ
  traceEnv ∘ₗ (L * Q * (Q * L * Q) ^ k * Q)

/-- The `k`-th reading of the kernel, its `k`-th time derivative at lag `0`:
`R L Q (QLQ)ᵏ Q L J`. -/
def memoryReading (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (k : ℕ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  sourceReading H τ k ∘ₗ liouvillian H ∘ₗ attachRef τ

/-- The table of kernel readings: block `(i, j)` is the reading `i + j`, written out on the matrix
units of the visible part. -/
def memoryTable [DecidableEq m] (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (N : ℕ) :
    Matrix (Fin N × (m × m)) (Fin N × (m × m)) ℂ :=
  Matrix.of fun p q ↦
    memoryReading H τ (p.1 + q.1) (Matrix.single q.2.1 q.2.2 1) p.2.1 p.2.2

/-- The initial matrices whose hidden source has no reading at all. -/
def silentStarts (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) :
    Submodule ℂ (Matrix (m × n) (m × n) ℂ) :=
  ⨅ k : ℕ, LinearMap.ker (sourceReading H τ k)

/-- The joint matrices that never show: every reading `R Lᵏ` of them vanishes. No reference matrix
enters. -/
def neverSeen (H : Matrix (m × n) (m × n) ℂ) : Submodule ℂ (Matrix (m × n) (m × n) ℂ) :=
  ⨅ k : ℕ, LinearMap.ker (traceEnv (m := m) (n := n) ∘ₗ liouvillian H ^ k)

@[simp] theorem realCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E →ₗ[ℂ] F) (x : E) : realCLM f x = f x := rfl

theorem traceEnv_attachRef (τ : Matrix n n ℂ) (hτ : τ.trace = 1) (σ : Matrix m m ℂ) :
    traceEnv (attachRef τ σ) = σ := by
  ext i j
  have : ∑ k, τ k k = 1 := hτ
  simp [traceEnv, attachRef, ← Finset.mul_sum, this]

theorem split (τ : Matrix n n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    attachRef τ (traceEnv ρ) + irrelevantProj τ ρ = ρ := by
  simp [irrelevantProj]

theorem irrelevantProj_idem (τ : Matrix n n ℂ) (hτ : τ.trace = 1) (ρ : Matrix (m × n) (m × n) ℂ) :
    irrelevantProj τ (irrelevantProj τ ρ) = irrelevantProj τ ρ := by
  have h : traceEnv (irrelevantProj τ ρ) = 0 := by
    simp [irrelevantProj, traceEnv_attachRef τ hτ]
  conv_rhs => rw [← split τ (irrelevantProj τ ρ), h, map_zero, zero_add]

/-- The hidden part splits into the correlation relative to `ρE` and the mismatch `ρE − τ`. -/
theorem irrelevant_part_decomposition (ρ : Matrix (m × n) (m × n) ℂ) (ρE τ : Matrix n n ℂ) :
    irrelevantProj τ ρ =
      (ρ - traceEnv ρ ⊗ₖ ρE) + traceEnv ρ ⊗ₖ (ρE - τ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [irrelevantProj, attachRef, mul_sub]

/-- **The Nakajima–Zwanzig memory equation, finite and exact.** Let `ρ′ = −i[H, ρ]` on a finite
visible-and-environment system and let `Tr τ = 1`. With `R` the partial trace, `J σ = σ ⊗ τ` and
`Q = 1 − J R`, the visible marginal satisfies
`(Rρ)′(t) = R L J (Rρ)(t) + R L Q exp(t QLQ) Q ρ(0) + ∫₀ᵗ R L Q exp((t−s) QLQ) Q L J (Rρ)(s) ds`.
The middle term, the initial hidden source, is kept: nothing is assumed about `ρ(0)`. -/
theorem density_memory_equation (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (hτ : τ.trace = 1) (ρ : ℝ → Matrix (m × n) (m × n) ℂ)
    (hρ : ∀ t, HasDerivAt ρ (liouvillian H (ρ t)) t) (t : ℝ) :
    let R := realCLM (traceEnv (m := m) (n := n))
    let J := realCLM (attachRef (m := m) τ)
    let L := realCLM (liouvillian H)
    let Q := realCLM (irrelevantProj (m := m) τ)
    HasDerivAt (fun s ↦ R (ρ s))
      (R (L (J (R (ρ t)))) + R (L (Q (exp (t • (Q ∘L L ∘L Q)) (Q (ρ 0))))) +
        ∫ s in (0 : ℝ)..t,
          R (L (Q (exp ((t - s) • (Q ∘L L ∘L Q)) (Q (L (J (R (ρ s))))))))) t := by
  intro R J L Q
  have hs (A) : J (R A) + Q A = A := split τ A
  have hQ (A) : Q (Q A) = Q A := irrelevantProj_idem τ hτ A
  have hL (s : ℝ) : L (ρ s) = L (J (R (ρ s))) + L (Q (ρ s)) := by rw [← map_add, hs]
  refine visible_continuous_memory_equation (R ∘L L ∘L J) (R ∘L L ∘L Q) (Q ∘L L ∘L J)
    (Q ∘L L ∘L Q) (fun s ↦ R (ρ s)) (fun s ↦ Q (ρ s)) (fun s ↦ ?_) (fun s ↦ ?_) t
  · have h := R.hasFDerivAt.comp_hasDerivAt s (hρ s)
    change HasDerivAt (fun s ↦ R (ρ s)) (R (L (ρ s))) s at h
    rw [hL s, map_add] at h
    change HasDerivAt (fun s ↦ R (ρ s)) (R (L (J (R (ρ s)))) + R (L (Q (Q (ρ s))))) s
    rwa [hQ]
  · have h := Q.hasFDerivAt.comp_hasDerivAt s (hρ s)
    change HasDerivAt (fun s ↦ Q (ρ s)) (Q (L (ρ s))) s at h
    rw [hL s, map_add] at h
    change HasDerivAt (fun s ↦ Q (ρ s)) (Q (L (J (R (ρ s)))) + Q (L (Q (Q (ρ s))))) s
    rwa [hQ]

/-- Every initial joint matrix has exactly one evolution, so the memory equation is not vacuous. -/
theorem exists_unique_evolution (H : Matrix (m × n) (m × n) ℂ) (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ∃! ρ : ℝ → Matrix (m × n) (m × n) ℂ,
      ρ 0 = ρ₀ ∧ ∀ t, HasDerivAt ρ (liouvillian H (ρ t)) t := by
  let L := realCLM (liouvillian H)
  refine ⟨fun t ↦ exp (t • L) ρ₀, ⟨by simp, fun t ↦ ?_⟩, ?_⟩
  · exact ((hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t ρ₀)).congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  · rintro ρ ⟨h0, h⟩
    funext t
    rw [← h0]
    exact linear_solution L ρ h t

/-- The same equation for a fixed linear update `Φ` applied step by step. -/
theorem density_discrete_memory_equation (Φ : Module.End ℂ (Matrix (m × n) (m × n) ℂ))
    (τ : Matrix n n ℂ) (hτ : τ.trace = 1) (ρ : ℕ → Matrix (m × n) (m × n) ℂ)
    (hρ : ∀ k, ρ (k + 1) = Φ (ρ k)) (k : ℕ) :
    let Q := irrelevantProj (m := m) τ
    traceEnv (ρ (k + 1)) = traceEnv (Φ (attachRef τ (traceEnv (ρ k)))) +
      traceEnv (Φ (Q (((Q * Φ * Q) ^ k) (Q (ρ 0))))) +
      ∑ j ∈ Finset.range k, traceEnv (Φ (Q (((Q * Φ * Q) ^ (k - 1 - j))
        (Q (Φ (attachRef τ (traceEnv (ρ j)))))))) := by
  intro Q
  have hQ (A) : Q (Q A) = Q A := irrelevantProj_idem τ hτ A
  have hs (j) : Φ (ρ j) = Φ (attachRef τ (traceEnv (ρ j))) + Φ (Q (ρ j)) := by
    rw [← map_add, split]
  exact visible_memory_equation (traceEnv ∘ₗ Φ ∘ₗ attachRef τ) (traceEnv ∘ₗ Φ ∘ₗ Q)
    (Q ∘ₗ Φ ∘ₗ attachRef τ) (Q * Φ * Q) (fun j ↦ traceEnv (ρ j)) (fun j ↦ Q (ρ j))
    (fun j ↦ by
      change traceEnv (ρ (j + 1)) = traceEnv (Φ (attachRef τ (traceEnv (ρ j)))) +
        traceEnv (Φ (Q (Q (ρ j))))
      rw [hρ, hs, map_add, hQ])
    (fun j ↦ by
      change Q (ρ (j + 1)) = Q (Φ (attachRef τ (traceEnv (ρ j)))) + Q (Φ (Q (Q (ρ j))))
      rw [hρ, hs, map_add, hQ]) k
end Density

section Exchange
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The two-qubit exchange coupling `(g/2)(X⊗X + Y⊗Y)`: it swaps `∣01⟩` and `∣10⟩` with weight `g`. -/
def exchange (g : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (g : ℂ) else 0

/-- The coupling `Z ⊗ Z` of two qubits. -/
def zz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 = p.2 then 1 else -1

/-- A density matrix: the visible qubit in an even superposition, the environment in level `1`. -/
noncomputable def tilted : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2 = 1 ∧ q.2 = 1 then 1 / 2 else 0

noncomputable def exA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if (p = (0, 1) ∧ q = (0, 1)) ∨ (p = (1, 0) ∧ q = (1, 0)) then 1 / 2 else 0
noncomputable def exY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p = (0, 1) ∧ q = (1, 0) then -Complex.I / 2
    else if p = (1, 0) ∧ q = (0, 1) then Complex.I / 2 else 0
noncomputable def exZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p = (0, 1) ∧ q = (0, 1) then 1 / 2
    else if p = (1, 0) ∧ q = (1, 0) then -1 / 2 else 0

theorem liou_A (g : ℝ) : liouvillian (exchange g) exA = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [liouvillian, exchange, exA, Matrix.mul_apply, Fintype.sum_prod_type] <;> ring
theorem liou_Y (g : ℝ) : liouvillian (exchange g) exY = (2 * g) • exZ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [liouvillian, exchange, exY, exZ, Matrix.mul_apply, Fintype.sum_prod_type] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
theorem liou_Z (g : ℝ) : liouvillian (exchange g) exZ = (-(2 * g)) • exY := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [liouvillian, exchange, exY, exZ, Matrix.mul_apply, Fintype.sum_prod_type] <;> ring

noncomputable def exState (g s : ℝ) (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  exA + (s * Real.cos (2 * g * t)) • exY + (s * Real.sin (2 * g * t)) • exZ

theorem exState_solves (g s t : ℝ) :
    HasDerivAt (exState g s) (liouvillian (exchange g) (exState g s t)) t := by
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * g * t) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have h := ((hasDerivAt_const t exA).add ((hl.cos.const_mul s).smul_const exY)).add
    ((hl.sin.const_mul s).smul_const exZ)
  refine h.congr_deriv ?_
  have hr (r : ℝ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      liouvillian (exchange g) (r • A) = r • liouvillian (exchange g) A :=
    ((liouvillian (exchange g)).restrictScalars ℝ).map_smul r A
  rw [exState, map_add, map_add, hr, hr, liou_A, liou_Y, liou_Z, smul_smul, smul_smul]
  rw [zero_add, zero_add, add_comm]
  congr 2 <;> ring

theorem exState_marginal (g s t : ℝ) :
    traceEnv (exState g s t) = Matrix.diagonal
      ![((1 + s * Real.sin (2 * g * t)) / 2 : ℂ), ((1 - s * Real.sin (2 * g * t)) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceEnv, exState, exA, exY, exZ] <;> ring

theorem exState_init (g s : ℝ) (hs : s * s = 1) :
    exState g s 0 = Matrix.vecMulVec
      (fun p ↦ if p = (0, 1) then (1 / Real.sqrt 2 : ℂ) else if p = (1, 0) then s * Complex.I / Real.sqrt 2 else 0)
      (star (fun p ↦ if p = (0, 1) then (1 / Real.sqrt 2 : ℂ) else if p = (1, 0) then s * Complex.I / Real.sqrt 2 else 0)) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
  have h2' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, h2]
  have hs' : (s : ℂ) ^ 2 = 1 := by rw [sq, ← Complex.ofReal_mul, hs]; norm_num
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [exState, exA, exY, exZ, Matrix.vecMulVec_apply] <;> field_simp <;>
    simp [h2', hs', Complex.I_sq] <;> ring

open scoped ComplexOrder in
/-- **A hidden difference returns.** For the two-qubit exchange coupling with `g ≠ 0` there are two
evolutions from genuine density matrices whose visible marginals agree at time `0`, and at time
`π / (4g)` are the two opposite basis states. So the initial hidden source cannot be dropped. -/
theorem hidden_distinction_returns (g : ℝ) (hg : g ≠ 0) :
    ∃ ρ₁ ρ₂ : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ((ρ₁ 0).PosSemidef ∧ (ρ₁ 0).trace = 1) ∧ ((ρ₂ 0).PosSemidef ∧ (ρ₂ 0).trace = 1) ∧
      (∀ t, HasDerivAt ρ₁ (liouvillian (exchange g) (ρ₁ t)) t) ∧
      (∀ t, HasDerivAt ρ₂ (liouvillian (exchange g) (ρ₂ t)) t) ∧
      traceEnv (ρ₁ 0) = traceEnv (ρ₂ 0) ∧
      traceEnv (ρ₁ (Real.pi / (4 * g))) = Matrix.diagonal ![1, 0] ∧
      traceEnv (ρ₂ (Real.pi / (4 * g))) = Matrix.diagonal ![0, 1] := by
  have hst (s : ℝ) (hs : s * s = 1) :
      (exState g s 0).PosSemidef ∧ (exState g s 0).trace = 1 := by
    refine ⟨?_, ?_⟩
    · rw [exState_init g s hs]; exact Matrix.posSemidef_vecMulVec_self_star _
    · simp [exState, exA, exY, exZ, Matrix.trace, Fintype.sum_prod_type]; norm_num
  have ht : 2 * g * (Real.pi / (4 * g)) = Real.pi / 2 := by field_simp; norm_num
  refine ⟨exState g 1, exState g (-1), hst 1 (by norm_num), hst (-1) (by norm_num),
    exState_solves g 1, exState_solves g (-1), ?_, ?_, ?_⟩
  · simp [exState_marginal]
  · rw [exState_marginal, ht, Real.sin_pi_div_two]; norm_num
  · rw [exState_marginal, ht, Real.sin_pi_div_two]; norm_num
end Exchange

end HiddenState
