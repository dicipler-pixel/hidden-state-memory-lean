# The exact memory equation of a visible marginal, in Lean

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

The four statements in `Challenge.lean`, which needs Mathlib only:

| Theorem | Says |
| :--- | :--- |
| `density_memory_equation` | the equation above, for every finite system, matrix `H` and time `t` |
| `exists_unique_evolution` | every initial matrix has exactly one evolution, so the equation is about something |
| `irrelevant_part_decomposition` | the hidden part is an initial correlation plus a mismatch of environment states |
| `hidden_distinction_returns` | two density matrices with the same visible part at time 0 whose visible parts are opposite basis states at time `π/(4g)` |

The last one shows why the source term cannot be dropped.

The library also proves the same elimination step by step (`visible_memory_equation`,
`density_discrete_memory_equation`), for bounded operators on real Banach spaces
(`visible_continuous_memory_equation`), the test that finitely many steps decide whether a hidden
state is ever seen (`source_eq_zero_iff_lt_finrank`), and the Laplace-transformed equation
(`transformed_trajectory_equation`).

## What is not claimed

Finite dimension only for the density matrices. Nothing here says the memory decays, that a Markov
approximation holds, or anything about a physical clock or thermodynamics.

## Check it

```bash
lake exe cache get
lake build
python3 scripts/numeric_check.py   # needs numpy and scipy; does not use Lean
```
