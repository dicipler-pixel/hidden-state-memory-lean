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
# The exact memory equation of a visible marginal

A finite quantum system is split into a visible part `m` and an environment `n`. The joint matrix
evolves by `ρ′ = −i[H, ρ]`; only its partial trace over `n` is watched. The visible part then obeys
an exact equation with three terms: an instantaneous one, one carried by the hidden part of the
initial state, and an integral over the visible past (Nakajima 1958, Zwanzig 1960). The last theorem
says when the visible part needs nothing but its own present: exactly when `H` has no coupling.

This file imports Mathlib only. Its definitions are those of `HiddenState/Density.lean`. Matrices
carry the entrywise sup norm; in finite dimension the choice of norm does not affect derivatives.
Nothing here concerns infinite environments, decay of the kernel or a Markov limit.
-/

@[expose] public section

namespace HiddenState

open scoped Kronecker
open NormedSpace MeasureTheory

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

/-- The two-qubit exchange coupling `(g/2)(X⊗X + Y⊗Y)`: it swaps `∣01⟩` and `∣10⟩` with weight `g`. -/
def exchange (g : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (g : ℂ) else 0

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
  sorry

/-- Every initial joint matrix has exactly one evolution, so the memory equation is not vacuous. -/
theorem exists_unique_evolution (H : Matrix (m × n) (m × n) ℂ) (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ∃! ρ : ℝ → Matrix (m × n) (m × n) ℂ,
      ρ 0 = ρ₀ ∧ ∀ t, HasDerivAt ρ (liouvillian H (ρ t)) t := by
  sorry

/-- The hidden part splits into the correlation relative to `ρE` and the mismatch `ρE − τ`. -/
theorem irrelevant_part_decomposition (ρ : Matrix (m × n) (m × n) ℂ) (ρE τ : Matrix n n ℂ) :
    irrelevantProj τ ρ =
      (ρ - traceEnv ρ ⊗ₖ ρE) + traceEnv ρ ⊗ₖ (ρE - τ) := by
  sorry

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
  sorry

open scoped ComplexOrder in
/-- **When the visible present is enough.** Take any matrix `H` on a finite visible-and-environment
system. Every two evolutions that start from density matrices with the same visible marginal keep
the same visible marginal for ever, exactly when `H = A ⊗ 1 + 1 ⊗ B`, that is, when `H` does not
couple the two parts. With any coupling at all, some hidden difference shows. -/
theorem marginal_self_contained_iff [DecidableEq m] [DecidableEq n]
    (H : Matrix (m × n) (m × n) ℂ) :
    (∀ ρ₁ ρ₂ : ℝ → Matrix (m × n) (m × n) ℂ,
      ((ρ₁ 0).PosSemidef ∧ (ρ₁ 0).trace = 1) → ((ρ₂ 0).PosSemidef ∧ (ρ₂ 0).trace = 1) →
      (∀ t, HasDerivAt ρ₁ (liouvillian H (ρ₁ t)) t) →
      (∀ t, HasDerivAt ρ₂ (liouvillian H (ρ₂ t)) t) →
      traceEnv (ρ₁ 0) = traceEnv (ρ₂ 0) → ∀ t, traceEnv (ρ₁ t) = traceEnv (ρ₂ t)) ↔
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B := by
  sorry

end HiddenState
