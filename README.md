# How much of a hidden environment the memory of a quantum marginal shows, in Lean

Split a finite quantum system into a part you watch and an environment you do not. The whole evolves
by `ρ′ = −i[H, ρ]`; you see only the partial trace. The visible part then obeys an exact equation:

```text
(Rρ)′(t) = R L J (Rρ)(t) + R L Q exp(t QLQ) Q ρ(0) + ∫₀ᵗ R L Q exp((t−s) QLQ) Q L J (Rρ)(s) ds
```

`R` is the partial trace, `L` the generator, `J σ = σ ⊗ τ` attaches a reference matrix `τ` of trace
one, and `Q = 1 − J R`. This is the Nakajima–Zwanzig equation (1958, 1960) in finite dimension. The
middle term is the source, carried by the hidden part of the initial state. The last term is memory.

The reference `τ` is a free choice, and the memory kernel depends on it. This repository answers: **how
much of the hidden part can the kernel show, and which reference shows the most?**

## The answer

Some joint matrices never show in the marginal at any time (`neverSeen H`). What is left over,
`dim (all joint matrices ⧸ neverSeen H)`, counts the directions that do show. It depends on `H` and the
split alone. Of these, `|m|²` are the marginal itself; the rest are hidden.

| Theorem | Says |
| :--- | :--- |
| `rank_memoryTable_le` | for every `H`, every reference of trace one and every table size, the rank of the table of kernel readings plus `\|m\|²` is at most that number |
| `rank_memoryTable_mixed_eq` | for Hermitian `H`, the evenly mixed reference `1/n` reaches it |
| `finite_references_that_undercount` | for Hermitian `H`, on the line from the evenly mixed reference to any other reference of trace one, only finitely many points fall short (the parameter may be complex) |
| `least_hidden_coordinates` | for Hermitian `H`, the number less `\|m\|²` is the least number of hidden coordinates with which a time-independent linear model can have the readings of the mixed kernel; for every reference a model of that size exists |
| `kernel_silent_iff_uncoupled` | for Hermitian `H` and a positive definite reference, the kernel vanishes exactly when `H = A ⊗ 1 + 1 ⊗ B`, and its value at lag zero already decides it |
| `empty_level_hides_coupling` | a reference with an empty level can hide a coupling completely: for `Z ⊗ Z` and a pure reference the kernel is zero at every lag, while a density matrix still has a source that is not zero |

The kernel is what uncorrelated starts `σ ⊗ τ` feel. So for Hermitian `H`, the rank
of what is read from uncorrelated starts with an evenly mixed environment equals the number of hidden
directions that any start, correlated or not, can show. The evenly mixed reference is not the only one
that does this: on every line through it, all but finitely many references do.

Two statements tie the definitions to their meaning: `mem_neverSeen_iff` (a matrix is in `neverSeen H`
exactly when its evolution has zero partial trace at all times) and `visibleKernel_hasSum` (the
readings are the time derivatives of the kernel at lag zero).

**The hypotheses matter.** Being positive definite is enough to detect a coupling but not to count:
`scripts/undercount_check.py` gives, in exact arithmetic, a positive definite reference that shows 4 of
6 hidden directions, one of the finitely many exceptions on its line. Hermitian `H` is needed for equality: for `H = E₀₁ ⊗ E₀₁` on two qubits the mixed
kernel shows none of 2. Both examples are computed, not proved in Lean.

## The equation behind it

| Theorem | Says |
| :--- | :--- |
| `density_memory_equation` | the equation above, for every finite system, matrix `H` and time `t`, with no assumption on the initial state |
| `exists_unique_evolution` | every initial matrix has exactly one evolution |
| `hidden_distinction_returns` | two density matrices with the same visible part at time 0 whose visible parts are opposite basis states at time `π/(4g)`, so the source cannot be dropped |
| `marginal_self_contained_iff` | the visible present decides the visible future, for all density matrices, exactly when `H = A ⊗ 1 + 1 ⊗ B` |

## How the proofs go

*Upper bound.* The table of kernel readings factors through the readings of the source, so its rank is
at most the dimension the source can show. A joint matrix never shows exactly when its marginal is zero
and its source is silent, so that dimension plus `|m|²` is the intrinsic number (`finrank_seen`). It is
the same for every reference, although the source itself is not.

*Equality.* For the evenly mixed reference, attaching the environment is a multiple of the adjoint of
the partial trace in the Hilbert–Schmidt product, and `L` is skew-adjoint for Hermitian `H`. So what can
be written and what can be read are adjoint to each other (`reciprocal_mixed`), and the table, up to
signs and the factor `1/|n|`, is a Gram matrix. Its rank is the dimension the source can show.

*Almost every reference.* Along a line of references the entries of the table are polynomials in the
parameter. Fixed matrices cut the table at the evenly mixed point down to an identity. The
determinant of the same cut is a polynomial in the parameter, so it vanishes at finitely many points
only, and the upper bound does the rest.

*Least size.* A model with `r` coordinates factors the table through `r` dimensions, so `r` is at least
its rank. The space of all joint matrices modulo the starts with silent source is a model of exactly
that size.

*No coupling.* Started in `u u†` and read along `v ⊥ u`, the kernel at lag zero is
`2 (Tr BτB† − |Tr Bτ|²)`, where `B` is the block of `H` that carries `u` to `v`
(`first_reading_variance`). For a positive definite reference this vanishes only if `B` is a multiple of
the identity.

## What is known and what is not claimed

The equation is classical. Counting hidden dimension by the rank of a table of readings, and its meaning
as a least number of coordinates, goes back to Ho and Kalman (1966). That a memory kernel is a Gram
matrix of the source when the projection is orthogonal is the mechanism of Mori (1965). Zhang and Sarovar (arXiv:1401.5780) use system realization to identify Hamiltonians
from time traces, and Guo (arXiv:2205.06521) reconstructs a minimal environment from multi-time
measurements. For finite Markov chains, Churilov (arXiv:2610.13951) relates the rank of memory
derivatives to auxiliary coordinates. The fact behind `marginal_self_contained_iff` is known in
physics: Hayashi, Kimura and Ota (2003), and Sargolzahi (arXiv:2608.18977).

What is offered here is these ideas applied to the partial trace, where the reference is a free choice.
We searched for the rank statements for the Nakajima–Zwanzig kernel and did not find them stated;
whether they are new is not known.

**Earlier Lean work.** Liu's formalization for arXiv:2604.17058
([causality-open-quantum-systems-lean](https://github.com/KejunLiuGitHub/causality-open-quantum-systems-lean))
proves the Nakajima–Zwanzig equation, source included, for a bounded projection on a complex Banach
space (`hasDerivAt_projectedState_nz_exp`), separately builds the finite partial-trace projection, and
goes on to causality and Kramers–Kronig relations. The equation here was proved independently, before we knew of
that work, and uses none of its code. The counting, no-coupling and never-seen statements are not in it.

Finite dimension only for the density matrices. Nothing here says the memory decays, that a Markov
approximation holds, or anything about a physical clock or thermodynamics.

## Also in the library

The library also proves the same elimination step by step (`visible_memory_equation`,
`density_discrete_memory_equation`), for bounded operators on real Banach spaces
(`visible_continuous_memory_equation`), the test that finitely many steps decide whether a hidden
state is ever seen (`source_eq_zero_iff_lt_finrank`), the Laplace-transformed equation
(`transformed_trajectory_equation`), and for linear updates when two present states share a visible
future (`same_future_iff`), when the present reading alone is enough (`present_suffices_iff`), that
the number of readings cannot be lowered (`chain_sharp`), and a route that is present but dark
(`dark_route`).

`HiddenState/Rank.lean` treats one memory as a component with three wires (write `c`, keep `d`, read
`b`). For a reciprocal component (`dᴴ = −d`, `b = −cᴴ`) the signed table of its readings `b dʲ c` is
positive semidefinite and its rank is the number of hidden directions that can ever be read
(`rank_signedTable`). Components side by side add (`moment_parallel`), nested ones may be removed one
layer at a time with their sources kept (`nested_elimination`), and renaming the hidden coordinates
changes no reading (`moment_rename`). Changing the observer
acts only from outside (`moment_observe`), and running a component backwards transposes every reading
(`moment_reverse`). Reciprocity survives joining, nesting, running backwards, a mirrored change of
observer, and making one hidden layer visible (`Reciprocal.join`, `.reverse`, `.observe`,
`.reveal`), so the rank rule applies to whatever is assembled this way (`Reciprocal.rank_eq`). With the evenly
mixed reference the memory of a Hermitian `H` is such a component (`reciprocal_mixed`). One-way, dark
and damped examples show where the count fails without reciprocity. The version for the source at a
fixed reference is `rank_memoryTable_mixed`.

## Check it

```bash
lake exe cache get
lake build
python3 scripts/numeric_check.py   # needs numpy and scipy; does not use Lean
python3 scripts/rank_check.py      # exact arithmetic, no packages needed
python3 scripts/join_check.py      # needs numpy
python3 scripts/undercount_check.py  # exact arithmetic, needs sympy
python3 scripts/bound_check.py     # exact arithmetic modulo a prime, needs numpy
```
