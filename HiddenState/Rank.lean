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
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# How many hidden directions a memory really uses

A memory component has three wires: `c` writes, `d` keeps, `b` reads. Its readings at time zero are
the moments `b dʲ c`. When the component is reciprocal (`dᴴ = −d` and `b = −cᴴ`, the hidden part of a
skew-adjoint generator), the signed table of moments is a Gram matrix, and its rank is the number of
hidden directions that can ever be read. Without reciprocity this fails, and examples are given.
The rules for joining components side by side, for nesting them and for renaming the hidden
coordinates are below. The rank of a Hankel table as a minimal size is classical (Ho and Kalman).
-/

@[expose] public section

namespace HiddenState

open Matrix NormedSpace

section Moments
variable {v h h₁ h₂ : Type*} [Fintype h] [DecidableEq h]
  [Fintype h₁] [DecidableEq h₁] [Fintype h₂] [DecidableEq h₂]

/-- The `j`-th reading of a memory component: write, keep `j` times, read. -/
def moment (b : Matrix v h ℂ) (d : Matrix h h ℂ) (c : Matrix h v ℂ) (j : ℕ) : Matrix v v ℂ :=
  b * d ^ j * c

/-- The hidden states that are never read. -/
def dark (b : Matrix v h ℂ) (d : Matrix h h ℂ) : Submodule ℂ (h → ℂ) :=
  ⨅ k : ℕ, LinearMap.ker (b * d ^ k).mulVecLin

theorem mem_dark {b : Matrix v h ℂ} {d : Matrix h h ℂ} {y : h → ℂ} :
    y ∈ dark b d ↔ ∀ k : ℕ, (b * d ^ k) *ᵥ y = 0 := by
  rw [dark, Submodule.mem_iInf]; rfl

/-- The written states `c, d c, …`, one block column for each step below `r`. -/
def written (d : Matrix h h ℂ) (c : Matrix h v ℂ) (r : ℕ) : Matrix h (Fin r × v) ℂ :=
  Matrix.of fun y p ↦ (d ^ (p.1 : ℕ) * c) y p.2

/-- The signed table of readings: block `(i, j)` is `(−1)^(i+1) · b d^(i+j) c`. -/
def signedTable (b : Matrix v h ℂ) (d : Matrix h h ℂ) (c : Matrix h v ℂ) (r : ℕ) :
    Matrix (Fin r × v) (Fin r × v) ℂ :=
  Matrix.of fun p q ↦ (-1) ^ ((p.1 : ℕ) + 1) * moment b d c (p.1 + q.1) p.2 q.2

theorem conjTranspose_keep_pow {d : Matrix h h ℂ} (hd : dᴴ = -d) (i : ℕ) :
    (d ^ i)ᴴ = (-1 : ℂ) ^ i • d ^ i := by
  rw [conjTranspose_pow, hd, ← neg_one_smul ℂ d, smul_pow]

/-- For a reciprocal component the inner products of written states are signed readings. -/
theorem signed_gram {d : Matrix h h ℂ} (hd : dᴴ = -d) (c : Matrix h v ℂ) (i j : ℕ) :
    (d ^ i * c)ᴴ * (d ^ j * c) = (-1 : ℂ) ^ (i + 1) • moment (-cᴴ) d c (i + j) := by
  have h1 : cᴴ * d ^ i * (d ^ j * c) = cᴴ * d ^ (i + j) * c := by
    rw [pow_add]; simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, conjTranspose_keep_pow hd, moment, Matrix.mul_smul, Matrix.smul_mul, h1,
    Matrix.neg_mul, Matrix.neg_mul, smul_neg, ← neg_smul, pow_succ]
  congr 1; ring

theorem signedTable_eq_gram {d : Matrix h h ℂ} (hd : dᴴ = -d) (c : Matrix h v ℂ) (r : ℕ) :
    signedTable (-cᴴ) d c r = (written d c r)ᴴ * written d c r := by
  ext p q
  have := congrFun (congrFun (signed_gram hd c p.1 q.1) p.2) q.2
  rw [Matrix.smul_apply, smul_eq_mul] at this
  rw [signedTable, Matrix.of_apply, ← this]
  rfl

open scoped ComplexOrder in
/-- The signed table of a reciprocal memory has no negative direction. A negative value is
therefore a witness that a component is not reciprocal. -/
theorem signedTable_posSemidef [Finite v] {d : Matrix h h ℂ} (hd : dᴴ = -d) (c : Matrix h v ℂ) (r : ℕ) :
    (signedTable (-cᴴ) d c r).PosSemidef := by
  rw [signedTable_eq_gram hd]; exact posSemidef_conjTranspose_mul_self _

/-- For a reciprocal component, a hidden state is never read exactly when it is orthogonal to the
first `dim` written states. -/
theorem dark_eq_ker [Fintype v] {d : Matrix h h ℂ} (hd : dᴴ = -d) (c : Matrix h v ℂ) :
    dark (-cᴴ) d = LinearMap.ker ((written d c (Fintype.card h))ᴴ).mulVecLin := by
  have key (y : h → ℂ) (i : ℕ) (a : v) :
      (star fun z ↦ (d ^ i * c) z a) ⬝ᵥ y = (-1 : ℂ) ^ (i + 1) * ((-cᴴ * d ^ i) *ᵥ y) a := by
    have h1 : (star fun z ↦ (d ^ i * c) z a) ⬝ᵥ y = ((d ^ i * c)ᴴ *ᵥ y) a := rfl
    rw [h1, conjTranspose_mul, conjTranspose_keep_pow hd, Matrix.mul_smul, smul_mulVec,
      Matrix.neg_mul, neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, pow_succ]
    ring
  ext y
  rw [mem_dark, LinearMap.mem_ker, mulVecLin_apply]
  have cut : (∀ k : ℕ, (-cᴴ * d ^ k) *ᵥ y = 0) ↔
      ∀ k < Fintype.card h, (-cᴴ * d ^ k) *ᵥ y = 0 := by
    have := source_eq_zero_iff_lt_finrank (-cᴴ).mulVecLin (toLinAlgEquiv' d) y
    simp only [← map_pow, toLinAlgEquiv'_apply, mulVecLin_apply, mulVec_mulVec,
      Module.finrank_fintype_fun_eq_card] at this
    exact this
  rw [cut]
  constructor
  · intro hy
    ext ⟨i, a⟩
    change (star fun z ↦ (d ^ (i : ℕ) * c) z a) ⬝ᵥ y = 0
    rw [key, hy i i.2, Pi.zero_apply, mul_zero]
  · intro hy k hk
    ext a
    have h2 : (star fun z ↦ (d ^ k * c) z a) ⬝ᵥ y = 0 := congrFun hy (⟨k, hk⟩, a)
    rw [key] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))

open scoped ComplexOrder in
/-- **The rank of the signed readings counts the hidden directions that can return.** For a
reciprocal component with `n` hidden coordinates, the signed table built from the readings
`b dʲ c`, `j ≤ 2n − 2`, has rank equal to the number of hidden directions modulo those that are
never read. -/
theorem rank_signedTable [Fintype v] [DecidableEq v] {d : Matrix h h ℂ} (hd : dᴴ = -d) (c : Matrix h v ℂ) :
    (signedTable (-cᴴ) d c (Fintype.card h)).rank =
      Module.finrank ℂ ((h → ℂ) ⧸ dark (-cᴴ) d) := by
  rw [signedTable_eq_gram hd, rank_conjTranspose_mul_self, ← rank_conjTranspose, dark_eq_ker hd,
    LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange _),
    rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ _) (Pi.basisFun ℂ _), toLin_eq_toLin', toLin'_apply']

open scoped ComplexOrder in
/-- A reciprocal component with no instantaneous reading writes nothing. -/
theorem moment_zero_eq_zero_iff (d : Matrix h h ℂ) (c : Matrix h v ℂ) :
    moment (-cᴴ) d c 0 = 0 ↔ c = 0 := by
  rw [moment, pow_zero, Matrix.mul_one, Matrix.neg_mul, neg_eq_zero, conjTranspose_mul_self_eq_zero]

/-- Side by side: two hidden parts that do not touch each other add their readings. -/
theorem moment_parallel (b₁ : Matrix v h₁ ℂ) (b₂ : Matrix v h₂ ℂ) (d₁ : Matrix h₁ h₁ ℂ)
    (d₂ : Matrix h₂ h₂ ℂ) (c₁ : Matrix h₁ v ℂ) (c₂ : Matrix h₂ v ℂ) (j : ℕ) :
    moment (fromCols b₁ b₂) (fromBlocks d₁ 0 0 d₂) (fromRows c₁ c₂) j =
      moment b₁ d₁ c₁ j + moment b₂ d₂ c₂ j := by
  rw [moment, fromBlocks_diagonal_pow, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [moment]

/-- Renaming the hidden coordinates changes no reading. -/
theorem moment_rename (b : Matrix v h ℂ) (d s t : Matrix h h ℂ) (c : Matrix h v ℂ)
    (hts : t * s = 1) (j : ℕ) : moment (b * t) (s * d * t) (s * c) j = moment b d c j := by
  have hp : (s * d * t) ^ j * s = s * d ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, mul_assoc (s * d) t s, hts, mul_one, ← mul_assoc, ih, mul_assoc,
        ← pow_succ]
  rw [moment, moment, Matrix.mul_assoc (b * t), ← Matrix.mul_assoc ((s * d * t) ^ j), hp,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc b, hts, Matrix.mul_one]

/-- Running a component backwards: write where it was read, read where it was written. Each reading
is transposed, so with one visible coordinate the kernel is unchanged. -/
theorem moment_reverse (b : Matrix v h ℂ) (d : Matrix h h ℂ) (c : Matrix h v ℂ) (j : ℕ) :
    moment cᵀ dᵀ bᵀ j = (moment b d c j)ᵀ := by
  simp only [moment, transpose_mul, transpose_pow, Matrix.mul_assoc]

/-- Changing the observer: an outside map in front of the write wire and one behind the read wire
act on every reading from outside. The keep part is untouched. -/
theorem moment_observe {v' : Type*} [Fintype v] (r : Matrix v' v ℂ) (w : Matrix v v' ℂ)
    (b : Matrix v h ℂ) (d : Matrix h h ℂ) (c : Matrix h v ℂ) (j : ℕ) :
    moment (r * b) d (c * w) j = r * moment b d c j * w := by
  simp only [moment, Matrix.mul_assoc]
end Moments

section Reciprocal
variable {v v' h h₁ h₂ : Type*}

/-- The socket the rank rule needs: the keep part loses nothing and the read wire is the mirror of
the write wire. -/
structure Reciprocal (b : Matrix v h ℂ) (d : Matrix h h ℂ) (c : Matrix h v ℂ) : Prop where
  keep : dᴴ = -d
  mirror : b = -cᴴ

/-- Joining and nesting: two reciprocal parts, with or without a reciprocal link `q` between them,
form a reciprocal part. Taking `b₂ = 0` and `c₂ = 0` nests the second part inside the first. -/
theorem Reciprocal.join {b₁ : Matrix v h₁ ℂ} {d₁ : Matrix h₁ h₁ ℂ} {c₁ : Matrix h₁ v ℂ}
    {b₂ : Matrix v h₂ ℂ} {d₂ : Matrix h₂ h₂ ℂ} {c₂ : Matrix h₂ v ℂ}
    (h₁' : Reciprocal b₁ d₁ c₁) (h₂' : Reciprocal b₂ d₂ c₂) (q : Matrix h₂ h₁ ℂ) :
    Reciprocal (fromCols b₁ b₂) (fromBlocks d₁ (-qᴴ) q d₂) (fromRows c₁ c₂) where
  keep := by
    rw [fromBlocks_conjTranspose, h₁'.keep, h₂'.keep, conjTranspose_neg,
      conjTranspose_conjTranspose, fromBlocks_neg, neg_neg]
  mirror := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, h₁'.mirror, h₂'.mirror]
    ext i (j | j) <;> rfl

/-- Moving the boundary: if the first hidden layer of a reciprocal part is made visible, what stays
hidden is again reciprocal, for the larger observer. -/
theorem Reciprocal.reveal {b₁ : Matrix v h₁ ℂ} {b₂ : Matrix v h₂ ℂ} {d₁ : Matrix h₁ h₁ ℂ}
    {p : Matrix h₁ h₂ ℂ} {q : Matrix h₂ h₁ ℂ} {d₂ : Matrix h₂ h₂ ℂ} {c₁ : Matrix h₁ v ℂ}
    {c₂ : Matrix h₂ v ℂ}
    (H : Reciprocal (fromCols b₁ b₂) (fromBlocks d₁ p q d₂) (fromRows c₁ c₂)) :
    Reciprocal (fromRows b₂ p) d₂ (fromCols c₂ q) where
  keep := by
    ext i j
    simpa using congrFun (congrFun H.keep (.inr i)) (.inr j)
  mirror := by
    ext (i | i) j
    · simpa using congrFun (congrFun H.mirror i) (.inr j)
    · have := congrFun (congrFun H.keep (.inl i)) (.inr j)
      simp only [conjTranspose_apply, fromBlocks_apply₂₁] at this
      simp [this]

/-- A reciprocal component run backwards is reciprocal. -/
theorem Reciprocal.reverse {b : Matrix v h ℂ} {d : Matrix h h ℂ} {c : Matrix h v ℂ}
    (H : Reciprocal b d c) : Reciprocal cᵀ dᵀ bᵀ where
  keep := by
    ext i j
    simpa using congrFun (congrFun H.keep j) i
  mirror := by
    ext i j
    simp [H.mirror]

/-- An outside change of observer keeps reciprocity when it is read back by its own mirror. -/
theorem Reciprocal.observe [Fintype v] {b : Matrix v h ℂ} {d : Matrix h h ℂ} {c : Matrix h v ℂ}
    (H : Reciprocal b d c) (w : Matrix v v' ℂ) : Reciprocal (wᴴ * b) d (c * w) where
  keep := H.keep
  mirror := by rw [conjTranspose_mul, H.mirror, Matrix.mul_neg]

open scoped ComplexOrder in
/-- **The rank rule as a component rule.** Whatever was built with `join`, `reveal`, `reverse` and
`observe`: the rank of the signed readings is the number of hidden directions that can return. -/
theorem Reciprocal.rank_eq [Fintype v] [DecidableEq v] [Fintype h] [DecidableEq h]
    {b : Matrix v h ℂ} {d : Matrix h h ℂ} {c : Matrix h v ℂ} (H : Reciprocal b d c) :
    (signedTable b d c (Fintype.card h)).rank = Module.finrank ℂ ((h → ℂ) ⧸ dark b d) := by
  obtain ⟨hd, rfl⟩ := H
  exact rank_signedTable hd c

end Reciprocal

section Examples

/-- One-way counterexample: nothing is written, so every reading of the kernel is zero, yet the
hidden start is read at once. Without reciprocity a zero table does not mean a dark component. -/
theorem one_way_returns :
    (∀ j, moment (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 j = 0) ∧
      dark (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = ⊥ := by
  refine ⟨fun j ↦ by simp [moment], ?_⟩
  rw [eq_bot_iff]
  intro y hy
  simpa using mem_dark.mp hy 0

/-- Dark diamond: two routes of equal strength `g` and opposite sign cancel, so every reading is
zero for every `g`, including `g ≠ 0` where both wires are live. -/
theorem dark_diamond (g γ : ℂ) (j : ℕ) :
    moment (!![g, -g] : Matrix (Fin 1) (Fin 2) ℂ) ((-γ) • 1) !![g; g] j = 0 := by
  rw [moment, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  ext a b; fin_cases a; fin_cases b; simp

/-- A hidden rotation. -/
def rotor (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(w : ℂ); (w : ℂ), 0]

/-- Same wires, same first two readings, different third reading. -/
theorem rotor_moments (w : ℝ) :
    moment (!![-1, 0] : Matrix (Fin 1) (Fin 2) ℂ) (rotor w) !![1; 0] 0 = !![-1] ∧
      moment (!![-1, 0] : Matrix (Fin 1) (Fin 2) ℂ) (rotor w) !![1; 0] 1 = !![0] ∧
      moment (!![-1, 0] : Matrix (Fin 1) (Fin 2) ℂ) (rotor w) !![1; 0] 2 = !![(w : ℂ) ^ 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [moment, rotor, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Damping is caught by the sign: for `d = −γ` the second diagonal entry of the signed table is
`−γ²g²`, negative for real nonzero `γ` and `g`. -/
theorem damped_sign (g γ : ℝ) :
    signedTable (!![-(g : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) !![-(γ : ℂ)] !![(g : ℂ)] 2 (1, 0) (1, 0) =
      -((γ : ℂ) ^ 2 * (g : ℂ) ^ 2) := by
  simp [signedTable, moment, pow_two, Matrix.mul_apply]; ring

/-- The triangle of Atlas card B197: three places in a ring, level `e`, link `t z`. -/
def triangle (e t : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(e : ℂ), t * z, t * star z; t * star z, e, t * z; t * z, t * star z, e]

/-- **The memory reads the cubic record.** Seen from one place, the second reading of the triangle
is the same for every loop phase, and the third contains `t³ (z³ + z̄³)`, the cubic datum. -/
theorem triangle_readings (e t : ℝ) (z : ℂ) (hz : z * star z = 1) :
    (triangle e t z ^ 2) 0 0 = e ^ 2 + 2 * t ^ 2 ∧
      (triangle e t z ^ 3) 0 0 = e ^ 3 + 6 * e * t ^ 2 + t ^ 3 * (z ^ 3 + star z ^ 3) := by
  have hz : z * (starRingEnd ℂ) z = 1 := hz
  constructor
  · simp [triangle, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (2 * (t : ℂ) ^ 2) * hz
  · simp [triangle, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (6 * (e : ℂ) * (t : ℂ) ^ 2) * hz

end Examples

section Nesting
variable {S E F G : Type*} [Ring S] [AddCommGroup E] [Module S E] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G]

/-- **Nesting.** Two hidden layers `y` and `w` that also talk to each other (`p`, `q`). Eliminate
the deeper layer with a left inverse `k₂`, then the first with a left inverse `k₁` of what is left
of it. The hidden sources `s₁`, `s₂` are carried through both steps. -/
theorem nested_elimination (a : Module.End S E) (b₁ : F →ₗ[S] E) (b₂ : G →ₗ[S] E)
    (c₁ : E →ₗ[S] F) (c₂ : E →ₗ[S] G) (d₁ : Module.End S F) (d₂ : Module.End S G)
    (p : G →ₗ[S] F) (q : F →ₗ[S] G) (k₂ : Module.End S G) (k₁ : Module.End S F)
    (hk₂ : ∀ w, k₂ (d₂ w) = w) (hk₁ : ∀ y, k₁ (d₁ y - p (k₂ (q y))) = y)
    (x x₀ : E) (y s₁ : F) (w s₂ : G) (hx : a x - b₁ y - b₂ w = x₀)
    (hy : d₁ y - c₁ x - p w = s₁) (hw : d₂ w - c₂ x - q y = s₂) :
    a x - b₂ (k₂ (c₂ x)) -
        (b₁ (k₁ (c₁ x + p (k₂ (c₂ x)))) + b₂ (k₂ (q (k₁ (c₁ x + p (k₂ (c₂ x))))))) =
      x₀ + b₂ (k₂ s₂) + (b₁ (k₁ (s₁ + p (k₂ s₂))) + b₂ (k₂ (q (k₁ (s₁ + p (k₂ s₂)))))) := by
  have e2 : w = k₂ s₂ + k₂ (c₂ x) + k₂ (q y) := by
    rw [← map_add, ← map_add, ← hw]
    conv_lhs => rw [← hk₂ w]
    congr 1; abel
  have e1 : y = k₁ (s₁ + p (k₂ s₂)) + k₁ (c₁ x + p (k₂ (c₂ x))) := by
    rw [← map_add]
    conv_lhs => rw [← hk₁ y]
    congr 1
    have hy' : d₁ y = s₁ + c₁ x + p w := by rw [← hy]; abel
    have hp : p w = p (k₂ s₂) + p (k₂ (c₂ x)) + p (k₂ (q y)) := by
      conv_lhs => rw [e2]
      rw [map_add, map_add]
    rw [hy', hp]; abel
  generalize hA : k₁ (s₁ + p (k₂ s₂)) = A at *
  generalize hB : k₁ (c₁ x + p (k₂ (c₂ x))) = B at *
  have hb : b₂ w = b₂ (k₂ s₂) + b₂ (k₂ (c₂ x)) + (b₂ (k₂ (q A)) + b₂ (k₂ (q B))) := by
    rw [e2, e1]; simp only [map_add]
  rw [← hx, hb, e1, map_add]; abel
end Nesting

section Continuous
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The memory kernel is silent at all later times exactly when every reading at time zero
vanishes. -/
theorem kernel_silent_iff (b : V →L[ℝ] U) (d : V →L[ℝ] V) (u : V) :
    (∀ t : ℝ, 0 ≤ t → b (exp (t • d) u) = 0) ↔ ∀ k : ℕ, b ((d ^ k) u) = 0 := by
  constructor
  · intro h0
    have H : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → b (exp (t • d) ((d ^ k) u)) = 0 := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        intro t ht
        have h1 : HasDerivAt (fun s : ℝ ↦ b (exp (s • d) ((d ^ k) u)))
            (b ((exp (t • d) * d) ((d ^ k) u))) t := by
          have := (hasDerivAt_exp_smul_const d t).clm_apply (hasDerivAt_const t ((d ^ k) u))
          have h2 := b.hasFDerivAt.comp_hasDerivAt t this
          simpa [Function.comp_def] using h2
        have h2 : HasDerivWithinAt (fun s : ℝ ↦ b (exp (s • d) ((d ^ k) u))) 0 (Set.Ici 0) t :=
          (hasDerivWithinAt_const t (Set.Ici 0) (0 : U)).congr (fun s hs ↦ ih s hs) (ih t ht)
        have h3 := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ h1.hasDerivWithinAt h2
        rw [pow_succ']; exact h3
    intro k
    simpa using H k 0 le_rfl
  · intro h t _
    let L : (V →L[ℝ] V) →L[ℝ] U := b.comp (ContinuousLinearMap.apply ℝ V u)
    have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • d)).mapL L
    have hz : ∀ n : ℕ, L ((n.factorial : ℝ)⁻¹ • (t • d) ^ n) = 0 := by
      intro n
      rw [map_smul, smul_pow, map_smul]
      change (n.factorial : ℝ)⁻¹ • t ^ n • b ((d ^ n) u) = 0
      rw [h n, smul_zero, smul_zero]
    simp only [hz] at hs
    exact hs.unique hasSum_zero
end Continuous

end HiddenState
