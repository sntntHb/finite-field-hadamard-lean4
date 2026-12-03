# Complete Classification of Hadamard-Type Matrices over Arbitrary Finite Fields (`FORM-20482`)

[![Verify Lean 4](https://github.com/sntntHb/finite-field-hadamard-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/finite-field-hadamard-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24705890.svg)](https://doi.org/10.5281/zenodo.24705890)
[![Unsolved Science PR #3219](https://img.shields.io/badge/unsolved--science-PR%20%233219-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3219)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24705890](https://doi.org/10.5281/zenodo.24705890) ([Record 24705890](https://zenodo.org/records/24705890))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24705889](https://doi.org/10.5281/zenodo.24705889)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **FORM-20482** (*Hadamard-type Matrices on Finite Fields and Some Open Problems*, Kojima 2019, OpenAlex [`W2988051409`](https://openalex.org/W2988051409)): complete necessary and sufficient existence conditions and non-cyclic structural families for both **zero-allowing** ($`H H^T = n I_n`$) and **nowhere-zero** ($`H \in (\mathbb{F}_q^\times)^{n \times n}`$) Hadamard-type matrices over arbitrary finite fields $`\mathbb{F}_q`$ ($`q = p^k`$).

---

## Main Classification Theorems Verified in Lean 4

In [`FiniteFieldHadamard.lean`](FiniteFieldHadamard.lean) (5,308 lines, 815 audited declarations, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Universal $`n = 1`$ & Even Orders (`order_one_htype`, `order_two_htype`, `char_divides_n_all_ones`, `even_nowhere_zero_htype_over_finite_field`, `char2_even_all_ones`):**
  Nowhere-zero H-type matrices exist unconditionally for $`n = 1`$ and every even $`n \ge 2`$ over **every** finite field $`\mathbb{F}_q`$ (including $`n = 2`$ with $`\left(\frac{2}{p}\right) = -1`$, missed in prior prime-field literature, via $`\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}`$).
- **Odd Characteristic ($`p \ge 3`$), Odd $`n \ge 3`$ (`odd_htype_implies_square`, `odd_square_implies_nowhere_zero_htype`):**
  Both zero-allowing and nowhere-zero H-type matrices exist **iff $`n \in (\mathbb{F}_{p^k})^2`$** (necessity via Laplace determinant & Jordan elimination $`(\det H)^2 = n^n`$; sufficiency via $`J_n`$ for $`p \mid n`$, $`cI_n - \frac{2}{c}J_n`$ for $`p \nmid n(n-2)`$, and Householder involutions for $`p \mid (n-2)`$). In particular, nowhere-zero H-type matrices exist for **all** $`n \ge 1`$ over every even-degree extension $`\mathbb{F}_{p^{2m}}`$.
- **Characteristic $`2`$ ($`\mathbb{F}_{2^k}`$), Odd $`n \ge 3`$:**
  - Zero-allowing always exists via $`I_n`$ (`char2_odd_id`).
  - Nowhere-zero over $`\mathbb{F}_2`$: **never** exists (`gf2_odd_ge3_no_nowhere_zero`).
  - Nowhere-zero over $`\mathbb{F}_4`$: **never** exists for $`n \in \{3, 5\}`$ (`gf4_n3_no_nowhere_zero`, `gf4_n5_no_nowhere_zero`), and **always** exists for odd $`n \ge 7`$ via bordered construction (`gf4_odd_ge7_nowhere_zero`).
  - Nowhere-zero over $`\mathbb{F}_{2^k}`$ ($`k \ge 3, q > 4`$): **always** exists for every odd $`n \ge 3`$ via char-2 Householder $`I_n + u u^T`$ (`char2_gt4_nowhere_zero`).
- **Five Structural Non-Cyclic Families:** Affine/cyclic (`nonstd_cyclic_htype`, `std_cyclic_htype`), $`2 \times 2`$ block-circulant (`blockCircEven_isHType`), Kronecker closure (`kron_isHType`), generalized Householder & skew-Paley conference (`householder_isHType`, `skewConference_isHType`), and finite-field Hartley/DFT matrices for $`4 \nmid n`$ (`hartley_isHType`, `hartley_nowhere_zero`).

---

## Repository Contents

- [`FiniteFieldHadamard.lean`](FiniteFieldHadamard.lean) — Pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (7/7 adversarial suites).
- [`paper/finite_field_hadamard.tex`](paper/finite_field_hadamard.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean FiniteFieldHadamard.lean
python verify_all.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
