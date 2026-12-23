# Wave-7 Sovereign Suite: Hadamard–ATG, All-Powers Additive Energy, Cyclotomic Gauss Bias–Rank, All-Prime $(\mathbb{Z}/p^2\mathbb{Z})^n$ Slice Rank, and Lovász Odd-Cycle Sandwiches in Zero-Mathlib Lean 4

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Repository:** [0thernes/erdos-142-hadamard-atg-powers-gauss-z9-and-lovasz-cycles](https://github.com/0thernes/erdos-142-hadamard-atg-powers-gauss-z9-and-lovasz-cycles)
- **Toolchain:** Lean `4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)
- **License:** Code under Apache-2.0 (`LICENSE`), Manuscripts & Documentation under CC-BY-4.0 (`LICENSE-DOCS`)
- **Peer-Review Status:** Research preprint and formalization artifact (**not peer reviewed**; AI-assisted under human direction).
- **Epistemic Boundary:** Erdős Problem #142 (\$10,000), Rudin's conjecture on squares in arithmetic progressions, quantitative quasipolynomial $r_4(N)$, polynomial $U^4(\mathbb{Z})$ inverse theorems, and exact Shannon capacities $\Theta(C_n)$ for odd $n \ge 7$ all remain **OPEN WORLDWIDE**. The theorem `m03_quadratic_spreadness_4ap_reduction_ONLY` is explicitly tagged `REDUCTION_ONLY` (conditional reduction with both non-vacuity and hypothesis-necessity controls).

---

## Five Zero-Overlap Sovereign Pillars

1. **Pillar 1 — Hadamard Determinant, Frobenius–AM-GM, Tao Diagonal Slice Rank, Coppersmith–Winograd Separation & $\mathbb{Z}[\sqrt{2}]$ Trace Transfer** (`Wave7Crowns/HadamardATGAndCWBridge.lean`, 2,292 lines, 41 public theorems):
   - Full Laplace determinant `detQ`, Gauss–Jordan uniqueness (`altRowForm_unique`), `detQ_mul`, `detQ_transpose`, constructive Gram–Schmidt orthogonalization, unconditional all-$s$ Hadamard determinant inequality `hadamard_det_sq_le_prod_row_norms` ($(\det A)^2 \le \prod_i \|A_i\|_2^2$), and all-$s$ Frobenius–AM-GM bound `hadamard_frob_amgm_all_s` ($s^s (\det A)^2 \le (\|A\|_F^2)^s$).
   - Unconditional all-$d$ Tao diagonal slice-rank theorem `tao_slice_rank_diag_exact`, Coppersmith–Winograd equal-cut-rank separation (`cwTensor3_slice_le_3` has slice rank $\le 3$ while `cwTensor3_all_three_cuts_full_rank` proves all three $d \times d$ matricizations have $\det = 1$ for all $d \ge 2$), and real-quadratic $\mathbb{Z}[\sqrt{2}]$ trace two-error split `quad_trace_two_error_split`.

2. **Pillar 2 — Effective All-$t$ Wigert–Ramanujan, Unconditional Zero-`abc` All-$d$-th-Powers Additive Energy & Rudin Bridge** (`Wave7Crowns/AllPowersAdditiveEnergyAndRudin.lean`, 1,348 lines, 31 public theorems):
   - Constructive all-$t \ge 1$ effective Wigert–Ramanujan divisor bound `wigert_ramanujan_all_t`: $\tau(n)^t \le ((2t)^t)^{2^t} \cdot n$ for all $n \ge 1, t \ge 1$.
   - All-degree $d \ge 2$ difference-to-divisor injection `power_diff_rep_le_tau` and unconditional zero-`abc` near-quadratic additive energy theorem `all_powers_energy_near_quadratic`: $(E(S) - |S|^2)^t \le ((2t)^t)^{2^t} M^d |S|^{2t}$ for every subset $S \subseteq \{0^d, 1^d, \dots, M^d\}$.
   - Exact Cauchy–Schwarz energy-sumset bridge `sumset_mul_energy_ge_pow4`, 3-square congruum identity `congruum_three_squares_ap`, exact finite square-AP witnesses (`squares_in_ap_Q5_ge_4`, `squares_in_ap_Q8_ge_5`), and Rudin energy-to-count bridge `rudin_energy_to_count_bridge`.

3. **Pillar 3 — Cyclotomic Gauss-Sum Analytic Rank, Cubic Hessian Bias–Kernel Bound, Rényi-2 Conditioning & Linear-vs-Quadratic Codimension Collapse** (`Wave7Crowns/GaussBiasRankAndLinearCodim.lean`, 1,461 lines, 31 public theorems):
   - Exact cyclotomic ring $\mathbb{Z}[\zeta_p]$ (`CycVec`, `cycEq`, `galoisEnergy`) with sharp projection inequality `cycIntVal_sq_le_galoisEnergy` ($(\text{cycIntVal } z)^2 \le (p-1)\cdot \text{galoisEnergy } z$) and linear character orthogonality `linear_expSum_const`.
   - Exact all-odd-prime bilinear Gauss-sum magnitude and analytic-rank law `gauss_sum_sq_eq_card_kernel`: $\text{galoisEnergy}(S_M) = (p - 1) p^n |\ker(M + M^T)|$ for every odd prime $p$, every $n$, and every matrix $M \in \mathbb{F}_p^{n \times n}$.
   - Exact all-odd-prime cubic derivative Hessian bias–kernel inequality `cubic_hessian_bias_kernel_bound`, Rényi-2 collision-energy subspace conditioning `renyi2_subspace_conditioning`, linear-vs-quadratic codimension collapse (`linear_vs_quadratic_codim_collapse`, `linear_vs_quadratic_codim_unbounded`), and the explicitly tagged `REDUCTION_ONLY` bridge `m03_quadratic_spreadness_4ap_reduction_ONLY`.

4. **Pillar 4 — All-Prime Carry Polynomial, Petrov–Pohoata / Speyer Slice Rank on $(\mathbb{Z}/p^2\mathbb{Z})^n$, Explicit Chernoff Bases & Pure-Kernel 1D Extremals** (`Wave7Crowns/AllPrimeP2Z9SliceRank.lean`, 2,834 lines, 25 public theorems):
   - All-prime Fermat-quotient carry polynomial identity `all_prime_carry_poly_identity` and explicit $p = 3$ carry polynomial `carry3_explicit_formula`.
   - Constructive RREF finite-field linear algebra `fp_kernel_large_support` and Tao diagonal slice-rank theorem over $\mathbb{F}_p$ (`fp_diag_le_slice_rank`).
   - Unconditional all-odd-prime Petrov–Pohoata / Speyer slice-rank theorem `petrov_pohoata_all_prime_p2_slice_rank`: $|A| \le 3 \cdot N_{p^2}(n)$ for every odd prime $p \ge 3$, every $n \ge 0$, and every 3-AP-free $A \subseteq (\mathbb{Z}/p^2\mathbb{Z})^n$.
   - Exact rational generating-function Chernoff bound `weighted_count_chernoff_qrat` yielding explicit all-$n$ crowns strictly beating Ellenberg–Gijswijt coset unions:
     - `r3_z9_all_n_explicit`: $|A| \le 3 \cdot (7847/1000)^n$ (`7.847^n < 8.265^n`, certified at $t = 13/16$),
     - `r3_z25_all_n_explicit`: $|A| \le 3 \cdot (2133/100)^n$ (`21.33^n < 22.31^n`, certified at $t = 12/13$),
     - `r3_z49_all_n_explicit`: $|A| \le 3 \cdot (4153/100)^n$ (`41.53^n < 43.09^n`, certified at $t = 23/24$),
     - `r3_coset_lifting_all_mt` & `r3_z9t_all_n_explicit`: universal subgroup-coset lifting $|A| \le 3 \cdot (7847 t / 1000)^n$ on $(\mathbb{Z}/(9t)\mathbb{Z})^n$.
   - Four pure-kernel (`0 native_decide`) exact 1D extremals via depth-9 binary-tree exhaustion: `r3_z9_1d_exact` ($= 4$), `r3_z8_1d_exact` ($= 4$), `r4_z8_1d_exact` ($= 5$, distinct 4-APs), `r4_z9_1d_exact` ($= 6$, distinct 4-APs).

5. **Pillar 5 — Lovász Kronecker-Telescoping Engine, Exact $\Theta(C_5) = \sqrt{5}$, Balanced-Binary Tower & Complete Two-Sided Sandwiches for $C_7, C_9, C_{11}, C_{13}, C_{15}$** (`Wave7Crowns/LovaszC5AndLowOddCycles.lean`, 2,380 lines, 50 public theorems):
   - Polymorphic SOS-kernel Kronecker-telescoping upper-bound engine over both `QRat` (`lovasz_upper_all_d_qrat`, `regular_sos_to_lovasz_qrat`) and `QS5` = $\mathbb{Q}(\sqrt{5})$ (`lovasz_upper_all_d_qs5`), proving $|S| \le \theta^d$ for all $d \ge 0$ without eigenvalues or real analysis.
   - Exact rank-2 $\mathbb{Q}(\sqrt{5})$ formalization of **Lovász's 1979 Shannon Capacity Theorem** $\Theta(C_5) = \sqrt{5}$ (`lovasz_c5_shannon_capacity_exact`): $\alpha(C_5^{\boxtimes d})^2 \le 5^d$ ($\forall d$) paired with $\alpha(C_5^{\boxtimes 2m}) \ge 5^m$ ($\forall m$).
   - Universal balanced-binary strong-product lower bound `balanced_binary_cn_D_lower`: $\alpha(C_n^{\boxtimes D}) \ge n^{D-1}$ for every $D \ge 1$ and $n \ge 2^D$ (unifying $\alpha(C_5^2) \ge 5$, $\alpha(C_9^3) \ge 81$, $\alpha(C_{17}^4) \ge 4{,}913$).
   - Sparse cyclic-Cholesky PSD engine `cyclic_cholesky_exact` & `lovasz_odd_cycle_all_d_upper` certifying exact rational all-$d$ Lovász upper bounds within $0.001\%\text{–}0.039\%$ of $\vartheta(C_n)$, paired with pure-kernel sharp lower bounds (`c7_5_lower_343`, `c7_4_lower_105`, `c9_3_lower_81`, `c11_3_lower_148`, `c13_3_lower_247`, `c15_3_lower_381`) bundled in `low_odd_cycles_complete_sandwich_C5_to_C15`:
     - $C_5$: exact $\Theta(C_5) = \sqrt{5}$ ($\alpha(C_5^d)^2 \le 5^d$, $\alpha(C_5^{2m}) \ge 5^m$),
     - $C_7$: $343^{1/5} \approx 3.214096 \le \Theta(C_7) \le 385/116 \approx 3.318966$,
     - $C_9$: $81^{1/3} \approx 4.326749 \le \Theta(C_9) \le 423/97 \approx 4.360825$,
     - $C_{11}$: $148^{1/3} \approx 5.289572 \le \Theta(C_{11}) \le 264/49 \approx 5.387755$,
     - $C_{13}$: $247^{1/3} \approx 6.274305 \le \Theta(C_{13}) \le 442/69 \approx 6.405797$,
     - $C_{15}$: $381^{1/3} \approx 7.249505 \le \Theta(C_{15}) \le 675/91 \approx 7.417582$.

---

## Verification & Replay

All 80 audited headline, core, and control declarations in `VerifyAxioms.lean` depend strictly on a subset of the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (with 9 declarations verified 0-axiom and 2 declarations verified choice-free `[propext, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms). See verbatim output in [`verify_axioms_output.txt`](verify_axioms_output.txt).

```bash
# 1. Full zero-Mathlib Lean 4.36.0 build (strict warningAsError = true, autoImplicit = false)
lake build

# 2. Independent Lean kernel checker
lake env leanchecker --fresh Wave7Crowns

# 3. Verbatim #print axioms audit (80 declarations)
lake env lean VerifyAxioms.lean | diff -u verify_axioms_output.txt -

# 4. Exact-integer zero-float AST-audited Python oracle + 5/5 negative tamper tests
python3 scripts/verify_wave7.py

# 5. README axiom envelope & hygiene guard
python3 scripts/check_readme_axioms.py

# 6. SHA-256 manifest verification
sha256sum -c CHECKSUMS.sha256
```

---

## Provenance & Archival Records

- **Monograph PDF:** `dist/Donahue_2026_erdos142_hadamard_atg_powers_gauss_z9_and_lovasz_cycles.pdf`
- **Clean-room arXiv Source Bundle:** `dist/arxiv_submission.tar.gz`
- **Cryptographic Checksums & RFC 3161 TSA:** `CHECKSUMS.sha256` + DigiCert timestamp token `CHECKSUMS.sha256.tsr`
- **Software Heritage SWHID & DOI:** Recorded in the `v1.0.0` GitHub Release and `0thernes-research-archive` upon ingestion (`doi: null` — no external DOI minted).
