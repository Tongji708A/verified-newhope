# Verified NewHope in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-newhope/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-newhope/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Post-quantum key exchange—a new hope* by Erdem Alkim, Léo Ducas, Thomas Pöppelmann, and Peter Schwabe (USENIX Security 2016, pp. 327–343 / [IACR ePrint 2015/1092](https://eprint.iacr.org/2015/1092)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **NewHope** (32 machine-checked declarations across 4 modules, kernel trust level 0):

- **`D̃_4` Voronoi Cell Geometry (`D4TildeGeometry.lean`)**: Formalizes the scaled `D̃_4 = ℤ^4 ∪ ((1/2)^4 + ℤ^4)` closest-vector decision predicate `|v_0| + |v_1| + |v_2| + |v_3| ≤ S` and proves the **3× `ℓ_1` error-radius expansion** (`3q/4` across 4 coordinates vs. `q/4` in 1D coordinatewise reconciliation).
- **Centered Binomial Sampling (`CenteredBinomialPsi.lean`)**: Models `ψ_k = ∑_{i < k} (a_i - b_i)` for bits `a_i, b_i ∈ {0, 1}` (`k = 16` in USENIX'16, `k = 8` in NewHope-NIST), proving exact range `[-k, k]`, negation symmetry under bit swap, and `k / 2` variance scaling.
- **Integer `HelpRec` / `Rec` Agreement (`HelpRecAgreement.lean`)**: Mechanizes integer-scaled 4-coordinate reconciliation without floating-point rounding, proving exact bit recovery whenever the 4-tuple noise satisfies `∑_{i=0}^3 |e_i| < 3q/4`.
- **Ephemeral Ring-LWE Key Exchange (`NewHopeRingLWE.lean`)**: Proves exact bilinear public-term cancellation `(a s + e) s' + e'' - (a s' + e') s = e s' - e' s + e''`, `ℓ_∞` polynomial-product bounds, and official `q = 12289, n = 1024` (`2048 ∣ q - 1`) negacyclic NTT parameters.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| 4D `D4-tilde` Voronoi cell `ℓ_1` norm geometry and the `3x` reconciliation radius gain over 1D rounding | `l1Norm4_nonneg`, `l1Norm4_neg`, `l1Norm4_triangle`, `d4_half_shift_separation`, `odd_one_le_abs`, `odd_coset_coord_lb`, `d4_coset_min_l1_distance`, `d4_voronoi_disjoint_balls` | [`D4TildeGeometry.lean`](VerifiedNewHope/D4TildeGeometry.lean) |
| Centered binomial distribution `ψ_k` support bounds, zero-mean symmetry, and variance accounting | `psiSample_eq_sum_sub`, `psiSample_swap_neg`, `psiSample_zero_of_eq`, `bitDiff_abs_le`, `sum_one_fin`, `psiSample_abs_le`, `psiSample_range_bounds`, `newhope_psi16_and_psi8_bounds` | [`CenteredBinomialPsi.lean`](VerifiedNewHope/CenteredBinomialPsi.lean) |
| Integer-scaled `LDDecode` / `HelpRec` / `Rec` 1-bit shared-key agreement under `ℓ_1 < 3q/4` noise | `abs_reverse`, `odd_one_le_abs`, `odd_coset_coord_lb`, `combined_hint_and_noise_below_2q`, `newhope_rec_decodes_zero`, `newhope_rec_decodes_one`, `newhope_3q4_vs_1d_q4_gain` | [`HelpRecAgreement.lean`](VerifiedNewHope/HelpRecAgreement.lean) |
| Ephemeral Ring-LWE key-exchange algebraic cancellation and `q = 12289, n = 1024` NTT parameters | `newhope_rlwe_key_diff`, `coeff_prod_abs_le`, `sum_const_fin`, `newhope_poly_inner_linf_bound`, `newhope_ntt_modulus_12289`, `newhope_static_secret_reuse_leak_witness`, `newhope_reused_error_cancels`, `newhope_unit_shift_isolates_secret`, `newhope_two_answers_expose_secret` | [`NewHopeRingLWE.lean`](VerifiedNewHope/NewHopeRingLWE.lean) |

Total machine-checked declarations audited: **32** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of NewHope, two verification problems bridging continuous lattice geometry and protocol deployment surfaced and were solved:

1. **Rational `[0, 1)^4 / D̃_4` Quotient Proofs vs. Exact Scaled-Integer C Arithmetic ([`D4TildeGeometry.lean`](VerifiedNewHope/D4TildeGeometry.lean), [`HelpRecAgreement.lean`](VerifiedNewHope/HelpRecAgreement.lean))**:
   - **Open Problem During Verification**: The NewHope paper proves reconciliation correctness over continuous real coordinates `[0, 1)^4 ⊂ ℝ^4`, whereas constant-time implementations scale by integer multiples of `q = 12289` and `2^r`, leaving a quantization gap between real `ℓ_1` norms and integer hint rounding.
   - **Our Solution**: We reformulate `D̃_4` Voronoi ball disjointness (`d4_voronoi_disjoint_balls`) and `HelpRec`/`Rec` bit decoding (`combined_hint_and_noise_below_2q`, `newhope_rec_decodes_zero`, `newhope_rec_decodes_one`) directly over scaled integers, while quantifying the exact `3q/4` vs. `q/4` 4D lattice coding gain (`newhope_3q4_vs_1d_q4_gain`).
2. **Catastrophic Key Exposure Under Static Secret/Noise Reuse ([`NewHopeRingLWE.lean`](VerifiedNewHope/NewHopeRingLWE.lean))**:
   - **Open Problem During Verification**: NewHope omits explicit active-CCA confirmation (`NewHope-Simple` / ephemeral TLS) because fresh secrets are sampled per session; if an implementation reuses a static Ring-LWE secret/error pair across queries, error cancellation breaks security immediately (`newhope_static_secret_reuse_leak_witness`).
   - **Our Solution**: Alongside honest ephemeral key-agreement difference bounds (`newhope_rlwe_key_diff`), we formalize the exact two-query secret-isolation witness (`newhope_two_answers_expose_secret`) to document why ephemeral key generation (or Fujisaki–Okamoto CCA transform) is mandatory.

## Scope

This repository mechanizes the `D̃_4` Voronoi `ℓ_1` geometry, centered binomial `ψ_k` support/symmetry, integer `HelpRec`/`Rec` correctness, and Ring-LWE key-exchange cancellation of NewHope. Cramér–Chernoff failure probability `2^{-60}` tail integrals and SHAKE-128 seed pseudorandomness remain analytical assumptions outside this formalization.

## Axiom Audit

[`VerifiedNewHope/Audit/Axioms.lean`](VerifiedNewHope/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedNewHope/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_newhope,
  author       = {Xu, Hao},
  title        = {{Verified NewHope}: A {Lean~4} Formalization of {$\tilde{D}_4$} Lattice Reconciliation, Centered Binomial Noise, and {Ring-LWE} Key Exchange},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-newhope}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Post-quantum key exchange—a new hope* by Erdem Alkim, Léo Ducas, Thomas Pöppelmann, and Peter Schwabe (USENIX Security 2016, pp. 327–343 / [IACR ePrint 2015/1092](https://eprint.iacr.org/2015/1092)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
