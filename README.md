# Unconditional Resolution of Lemma A and Coagulation-Energy Formulation of the $x = 0$ Twin-Prime Frontier

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))

This repository contains the complete preprint and Lean 4 formalizations accompanying the paper:

> **Unconditional Resolution of the Primorial-Wheel Equidistribution Lemma (Lemma A) and Exact Coagulation-Energy Formulation of the $x = 0$ Twin-Prime Frontier**

**Zenodo:** DOI [10.5281/zenodo.24946083](https://doi.org/10.5281/zenodo.24946083) (v1.0.1, preprint and Lean files).

## Contents

- `paper/Paper15_Unconditional_LemmaA_and_Coagulation_Frontier_X0.pdf` — Compiled preprint (PDF).
- `paper/Paper15_Unconditional_LemmaA_and_Coagulation_Frontier_X0.tex` — LaTeX source.
- `lema_a/` — Complete Lean 4 formalization of **Lemma A** (6 modules, 2,346 lines, zero `sorry`, zero warnings, standard axioms only):
  - `LemaARoda.lean` (`passo1`, `passo2` — sub-block decomposition & second moment)
  - `LemaACRT.lean` (`passo3` — exact CRT peeling)
  - `LemaAMoeda.lean` (`abs_G_le`, `passo4` — single-element coin expansion)
  - `LemaAVariancia.lean` (`soma_S_inicial`, `passo5` — local zero-mean pair-correlation bounds)
  - `LemaAPrimos.lean` (`guloso`, `Bfat_le` — Chebyshev-based prime estimates)
  - `LemaA.lean` (`lema_A_explicito`, `lema_A`, `lema_A_telegrafo` — explicit bound, from which the paper derives $\mathrm{RMS} \le C\,W^{1-1/512}(\log W)^{46}$, and asymptotic equidistribution)
- `lema_b_coagulacao/CoagulacaoX0.lean` — Complete Lean 4 formalization of the **$x = 0$ obstructions and coagulation-energy theorems** (708 lines, zero `sorry`, zero warnings, standard axioms only):
  - CRT scale clash (`theta_ge_quarto`, `teto_crt_em_x0`, `conflito_escalas_crt`)
  - Local $L^1$ obstruction (`soma_hp_zero`, `norma_L1_hp_eq_quatro`)
  - Prime-by-prime telegraph contraction (`contracao_telegrafo`, `contracao_telegrafo_abs`)
  - Arithmetic kill isolation modulo 6 (`coprimo6_iff_dvd6`, `abates_isolados_mod6`)
  - Discrete Smoluchowski gap-coagulation energy (`energia_fusao_isolada`, `energia_fusao_isolada_mono`)
  - Cauchy–Schwarz survivor floor (`cota_cauchy_schwarz_lacunas`, `nao_gelificacao_implica_sobrevivente`)
  - Discrete Gronwall non-gelification criterion (`gronwall_energia`, `criterio_nao_gelificacao`)
  - Exact BBGKY–Buchstab factorization (`fatoracao_bbgky`, `buchstab_telescopica`)

## Verification Environment

All Lean 4 files compile cleanly from scratch under **Lean 4.32.0 + Mathlib v4.32.0** with exit code `0`, zero warnings, zero `sorry`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Related Work

- Prior Haar-wavelet wheel reduction: [`LeonardoArzeno/dc-transfer-haar-wheel`](https://github.com/LeonardoArzeno/dc-transfer-haar-wheel), DOI: [10.5281/zenodo.24936649](https://doi.org/10.5281/zenodo.24936649).
