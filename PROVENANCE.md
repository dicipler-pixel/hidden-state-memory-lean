# Provenance

- The memory equation and the return example follow the author's roadmap "Hidden-state elimination and memory kernels",
  TauCetiProject/TauCetiRoadmap pull request 5418.
- `hidden_variation_of_constants`, `visible_memory_equation`, `visible_history_eq_iff_source_eq` and
  the definitions beside them are taken from that roadmap's earlier files.
- `HiddenState/Forget.lean` follows the section "What a present observation can forget" of the
  author's private note Reading Backward (28 December 2026).
- Everything else was proved for this repository from Mathlib. No Tau Ceti library code is used.
- `same_future_iff` and `present_suffices_iff` restate, with new short proofs,
  `future_decided_by_first_dim_steps` and one direction of `present_observation_closes_iff` from the
  author's earlier repository dirac-time-lean (`DiracTime/Headline.lean`).
- `HiddenState/Rank.lean` was prompted by the author's private hidden-memory blueprint of 29 December
  2026, whose signed Gram identity it proves. The triangle in it is Atlas card B197.
- `HiddenState/Join.lean` was written on 29 December 2026 to join the memory equation to the rank rule.
  Its rank and no-coupling statements are not in the roadmap. The question comes from the author's private
  blueprint; the statements were worked out here.
- Kejun Liu's Lean formalization of the Nakajima-Zwanzig equation (arXiv:2604.17058) was found on
  29 December 2026, after the equation had been proved here. None of its code is used.
