# The exact memory equation of a visible marginal, and what its kernel shows, in Lean

Split a finite quantum system into a part you watch and a part you do not. The whole evolves by
`ρ′ = −i[H, ρ]`, but you only see the partial trace over the hidden part. What equation does the
visible part obey by itself?

It obeys an exact one, with three terms:

1. an instantaneous term, from the visible state now;
2. a source term, carried by the hidden part of the initial state;
3. a memory term, an integral over the visible past.

```text
(Rρ)′(t) = R L J (Rρ)(t) + R L Q exp(t QLQ) Q ρ(0) + ∫₀ᵗ R L Q exp((t−s) QLQ) Q L J (Rρ)(s) ds
```

Here `R` is the partial trace, `J σ = σ ⊗ τ` attaches a fixed reference matrix of trace one, `L` is
the generator and `Q = 1 − J R` keeps what `J R` drops. This is the Nakajima–Zwanzig equation
(1958, 1960) in finite dimension. The result is classical; this repository adds a machine-checked
proof with the source term kept and no assumption on the initial state.

## What is proved

The ten statements in `Challenge.lean`, which needs Mathlib only. First, the equation:

| Theorem | Says |
| :--- | :--- |
| `density_memory_equation` | the equation above, for every finite system, matrix `H` and time `t` |
| `exists_unique_evolution` | every initial matrix has exactly one evolution, so the equation is about something |
| `irrelevant_part_decomposition` | the hidden part is an initial correlation plus a mismatch of environment states |
| `hidden_distinction_returns` | two density matrices with the same visible part at time 0 whose visible parts are opposite basis states at time `π/(4g)` |
| `marginal_self_contained_iff` | the visible present decides the visible future, for all density matrices, exactly when `H = A ⊗ 1 + 1 ⊗ B`: no coupling |

The fourth shows why the source term cannot be dropped. The fifth says when no memory is needed at
all: with any coupling, however small, some hidden difference shows in the visible part. That fact is known in
physics: Hayashi, Kimura and Ota treated a time-independent Hamiltonian in 2003, and Sargolzahi
(arXiv:2608.18977) any fixed unitary evolution. Here it is stated for equal visible marginals and
machine-checked.

Then the join between the two hidden terms. The memory term has a kernel, which acts on the visible
past and depends on the chosen reference `τ`. The source term carries the hidden start. How much does
the first say about the second?

| Theorem | Says |
| :--- | :--- |
| `kernel_silent_iff_uncoupled` | if `H` is Hermitian and `τ` has no empty level, the kernel is silent exactly when nothing is coupled, and lag zero already decides it |
| `empty_level_hides_coupling` | if `τ` has an empty level, the kernel can be silent at every lag for a coupled system whose hidden start still shows |
| `rank_memoryTable_mixed` | if `H` is Hermitian and `τ` is evenly mixed, the rank of the table of kernel readings is the number of hidden directions the source can ever show |
| `visibleKernel_hasSum` | the readings used in that table are the time derivatives of the kernel at lag zero |
| `mem_silentStarts_iff` | a start counted as silent has a source that vanishes at all later times |

So one choice of reference, the evenly mixed one, lets the memory seen from starts `σ ⊗ 1/n`
count everything that any start, correlated or not, can show. Having no empty level is enough to detect a
coupling but not enough to count: `scripts/undercount_check.py` gives, in exact arithmetic, a
positive definite reference whose table has rank 4 while the source has 6 directions. Hermitian
`H` is needed too: for `H = E₀₁ ⊗ E₀₁` on two qubits every reading of the mixed kernel is zero, while
the source has 2 directions (checked by computation, not in Lean).

The proofs are short and the ideas are known. The first row rests on a lemma in `Join.lean`,
`first_reading_variance`: for Hermitian `H` and `τ` with `Tr τ = 1`, the kernel at lag zero, started in
`u u†` and read along `v ⊥ u`, is `2 (Tr BτB† − |Tr Bτ|²)`, where `B` is the block of `H` that carries
`u` to `v`. With no empty level this variance vanishes only if `B` is a multiple of the identity. The
third row applies the Ho–Kalman rank count to this equation: with the evenly mixed reference and
Hermitian `H`, writing and reading are adjoint to each other, so what can be written and what can be
read match. What is offered here is the exact statement for a partial trace and its machine-checked
proof, not a new rank principle.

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
and damped examples show where the count fails without reciprocity. That the rank of a table of readings is a minimal size is classical (Ho and
Kalman, 1966); for memory kernels of Markov chains see arXiv:2610.13951.

## What is not claimed

Finite dimension only for the density matrices. Nothing here says the memory decays, that a Markov
approximation holds, or anything about a physical clock or thermodynamics.

## Check it

```bash
lake exe cache get
lake build
python3 scripts/numeric_check.py   # needs numpy and scipy; does not use Lean
python3 scripts/rank_check.py      # exact arithmetic, no packages needed
python3 scripts/join_check.py      # needs numpy
python3 scripts/undercount_check.py  # exact arithmetic, needs sympy
```
