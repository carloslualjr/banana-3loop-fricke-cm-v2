# Arithmetic Geometry, Complex Multiplication, and Fricke Parity on the Three-Loop Unequal-Mass Banana K3 Family (Version 2.0)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25588165.svg)](https://doi.org/10.5281/zenodo.25588165)
[![Lean 4](https://img.shields.io/badge/Lean-4.37.1%20(zero%20imports)-blue)](https://live.lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-green.svg)](LICENSE)
[![Preprint: CC BY 4.0](https://img.shields.io/badge/Preprint-CC%20BY%204.0-lightgrey.svg)](https://doi.org/10.5281/zenodo.25588165)

Companion symbolic/numerical audits (Google Colab, Cells 43–51) and standalone pure Lean 4.37.1 formalization for:

> **Arithmetic Geometry, Complex Multiplication, and Fricke Parity on the Three-Loop Unequal-Mass Banana K3 Family (Version 2.0)**  
> **Author:** Carlos Alberto de Souza Costa Junior (Independent Researcher, December 2026)  
> **Preprint (Zenodo):** https://doi.org/10.5281/zenodo.25588165

---

## Overview of Verified Results

This repository archives the reproducible code and formal proof artifact behind Version 2.0, developed under a strict anti-overfitting and anti-false-positive audit protocol (separating prior foundations such as Duhr–Maggio 2025/2026, Lee–Pomeransky 2017, Broadhurst 2014/2016, Rohrlich 1996, Halberstadt 1998, and Green–Tao–Ziegler 2010/2012 from newly proved theorems and confirmed negative benchmarks):

1. **Birkhoff–Grothendieck Obstruction on $\mathbb{P}^1_v$ (Cells 43–44):** Global Fuchsification $M_{7,\mathrm{Fuchs}}(v,\epsilon)$ via $D_u = \mathrm{diag}(1,1,1,(v^2-4)^{-1},1,1,1)$ and symbolic proof for all generic $\epsilon$ that $\mathcal{E}_{\mathrm{norm}}^* \cong \mathcal{O}(-1)^{\oplus 2} \oplus \mathcal{O}(0)^{\oplus 3} \oplus \mathcal{O}(+1)^{\oplus 2}$, ruling out rational $\mathbb{P}^1_v$ normalization without apparent singularities.
2. **Classification of $(u - t)^2 = 9$ and Duhr–Maggio Embedding (Cell 51 + Lean 4):** Exact characterization of $t = u - 3$ ($y_2 = 0$, $j = 0$) and $t = u + 3$ ($y_2 = \infty$, $j = 54000$) via $(u - t)^2 - 9 = 72 y_1 y_2 / (1 - 2y_1 y_2)^2$, verified over $50/50$ non-CM good primes.
3. **Explicit CM Endomorphism $\Gamma_3: X_u \dashrightarrow X_u$ and Motivic Splitting (Cells 45–46 + Lean 4):** Closed rational map over $\mathbb{Q}(u, \sqrt{-3})$ satisfying $\Gamma_3^*(\omega_{X_u}) = -\sqrt{-3}\,\omega_{X_u}$ and $\Gamma_3 \circ \Gamma_3 = (\mathrm{id}_S, [-3]_{\mathrm{fiber}})$, together with $115/115$ exact prime matches for $H^2_{\mathrm{tr}}(X_{4-v^2}) \cong H^1(E_v) \otimes H^1(E_0)$ ($E_0: y^2 = x^3 + 1$) and Klein-group Vélu action $E_{2/v} \sim_{\mathbb{Q}} E_v^{(-3)}$ under Fricke invariance of $L(H^2_{\mathrm{tr}}(X_u), s)$.
4. **Threshold Semistability, Fricke Parity Law, and Unconditional Infinitude under Weak BSD (Cells 47–49, 51 + Lean 4):** Universal semistability of $E_{a/b}$ at all $p \ge 5$ supported on the physical thresholds $p \mid b^4 u(3-u)$, exhaustive $2$- and $3$-adic classification (mod $32$ and mod $27$), $30/30$ exact functional-equation checks, Euclidean mod-$3$ parity identity ($1085/1085$), unconditional Green–Tao–Ziegler ($s = 2$) infinitude for all four Euclidean sign patterns $(\pm 1, \pm 1)$ in $0 < u, u' < 3$, and Nagell–Lutz infinite-order witnesses (including both sides of the double-vanishing pair $v = 11/10 \leftrightarrow 20/11$).
5. **Confirmed Negative Benchmark (Cell 46):** 22-digit PSLQ audit at $v = 1/2$ ($N = 20$) verifying $L(E_{1/2}, 1) = \frac{1}{12}\Omega(E_{1/2})$ while ruling out direct linear dependence of the $D = 2$ physical integral $B(15/4)$ on $L(E_{1/2}, 1)$ or $L(E_{1/2}, 2)$.
6. **Pure Lean 4.37.1 Mechanization (`BananaFrickeV2.lean`):** 15/15 audited core theorems verified with zero external imports (no `Mathlib`), zero warnings, and zero `sorryAx`.

---

## Repository Structure

| File | Description |
| :--- | :--- |
| `BananaFrickeV2_Audit_Cells43_51.ipynb` | Reproducible Google Colab notebook (`SymPy` / `mpmath`) executing all symbolic, finite-field, $L$-function, PSLQ, and Green–Tao–Ziegler audits (Cells 43–51). |
| `BananaFrickeV2.lean` | Standalone, zero-import Lean 4.37.1 formalization containing a kernel-verified bivariate polynomial normalizer over $\mathbb{Z}[x,y]$ and 15/15 axiom-audited theorems. |
| `CITATION.cff` | Machine-readable citation metadata linked to the Zenodo DOI. |
| `LICENSE` | MIT License for repository source code. |

---

## Reproducing the Verification

### 1. Lean 4 Formal Proof (`BananaFrickeV2.lean`)

No external dependencies or `Mathlib` are required.

- **Local CLI (Lean 4.37.1):**
  ```bash
  lean BananaFrickeV2.lean
