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
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The exact memory equation of a visible marginal

A finite quantum system is split into a visible part `m` and an environment `n`. The joint matrix
evolves by `ρ′ = −i[H, ρ]`; only its partial trace over `n` is watched. The visible part then obeys
an exact equation with three terms: an instantaneous one, one carried by the hidden part of the
initial state, and an integral over the visible past (Nakajima 1958, Zwanzig 1960). The visible part
needs nothing but its own present exactly when `H` has no coupling.

The integral term depends on the chosen reference matrix `τ`. The last theorems say how much its
kernel shows of the hidden start. If `H` is Hermitian and `τ` is positive definite, that is, has no
empty level, the kernel is silent exactly when there is no coupling. If `τ` has an empty level, a coupled system can have a silent kernel. If `τ` is evenly
mixed and `H` is Hermitian, the rank of the table of kernel readings is the number of hidden
directions the initial term can ever show.

This file imports Mathlib only. Its definitions are those of `HiddenState/Density.lean` and
`HiddenState/Join.lean`. Matrices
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

section Join
variable {m n : Type*} [Fintype m] [Fintype n]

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

/-- The kernel is the exponential series of its readings, so the readings are its time derivatives
at lag `0`. -/
theorem visibleKernel_hasSum (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ) (t : ℝ)
    (σ : Matrix m m ℂ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • memoryReading H τ k σ)
      (visibleKernel H τ t σ) := by
  sorry

/-- The source is silent at all later times exactly when every reading vanishes. -/
theorem mem_silentStarts_iff (H : Matrix (m × n) (m × n) ℂ) (τ : Matrix n n ℂ)
    (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ρ₀ ∈ silentStarts H τ ↔ ∀ t : ℝ, 0 ≤ t → hiddenSource H τ t ρ₀ = 0 := by
  sorry

end Join

/-- The coupling `Z ⊗ Z` of two qubits. -/
def zz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 = p.2 then 1 else -1

/-- A density matrix: the visible qubit in an even superposition, the environment in level `1`. -/
noncomputable def tilted : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2 = 1 ∧ q.2 = 1 then 1 / 2 else 0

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
  sorry

/-- The evenly mixed reference. -/
noncomputable def mixed (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ :=
  (Fintype.card n : ℂ)⁻¹ • 1

section Reference
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

open scoped ComplexOrder in
/-- **With no empty level, memory is silent exactly when nothing is coupled.** Let `H` be Hermitian
and let the reference `τ` be positive definite with trace one. If the memory kernel vanishes at lag
`0` on every visible matrix, then `H = A ⊗ 1 + 1 ⊗ B`; and in that case it vanishes at every lag. -/
theorem kernel_silent_iff_uncoupled (H : Matrix (m × n) (m × n) ℂ) (hH : H.IsHermitian)
    (τ : Matrix n n ℂ) (hτ : τ.PosDef) (hτ1 : τ.trace = 1) :
    ((∀ σ, visibleKernel H τ 0 σ = 0) ↔ ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      H = A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) ∧
    ((∀ σ, visibleKernel H τ 0 σ = 0) ↔ ∀ t σ, visibleKernel H τ t σ = 0) := by
  sorry

/-- **The mixed kernel counts what the source can show.** Let `H` be Hermitian and take the evenly
mixed reference. The rank of the table of kernel readings equals the dimension of the space of
initial matrices modulo those whose hidden source is silent. The table has `N` block rows and columns,
with `N` the number of entries of a joint matrix. So the memory seen from uncorrelated starts with an
evenly mixed environment already counts every hidden direction that any start can show. -/
theorem rank_memoryTable_mixed [Nonempty n] (H : Matrix (m × n) (m × n) ℂ) (hH : H.IsHermitian) :
    (memoryTable H (mixed n) (Fintype.card ((m × n) × (m × n)))).rank =
      Module.finrank ℂ (Matrix (m × n) (m × n) ℂ ⧸ silentStarts H (mixed n)) := by
  sorry

end Reference

end HiddenState
