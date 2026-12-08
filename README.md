# Unconditional Resolution of Lemma A, Lean-4 Verification of Partial Lemma B up to $\theta < 1/2$, and Coagulation-Energy Formulation of the $x = 0$ Twin-Prime Frontier

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))

This repository contains the complete preprint, Lean 4 formalizations, and reproducible verification scripts accompanying the paper (v2.0):

> **Unconditional Resolution of Lemma A, Lean-4 Verification of Partial Lemma B up to $\theta < 1/2$, and Exact Coagulation-Energy Formulation of the $x = 0$ Twin-Prime Frontier**

**Zenodo (Concept DOI, always resolves to latest version):** [10.5281/zenodo.24946082](https://doi.org/10.5281/zenodo.24946082) (v1.0.1: [10.5281/zenodo.24946083](https://doi.org/10.5281/zenodo.24946083)).

## Contents

- `paper/Paper15_Unconditional_LemmaA_and_Coagulation_Frontier_X0.pdf` — Compiled preprint (PDF, 13 pages, v2.0).
- `paper/Paper15_Unconditional_LemmaA_and_Coagulation_Frontier_X0.tex` — LaTeX source (v2.0).
- `lema_a/` — Complete Lean 4 formalization of **Lemma A** (6 modules, 2,346 lines, Lean 4.32.0 + Mathlib v4.32.0, zero `sorry`, zero warnings, standard axioms only):
  - `LemaARoda.lean` (`passo1`, `passo2` — sub-block decomposition & second moment)
  - `LemaACRT.lean` (`passo3` — exact CRT peeling)
  - `LemaAMoeda.lean` (`abs_G_le`, `passo4` — single-element coin expansion)
  - `LemaAVariancia.lean` (`soma_S_inicial`, `passo5` — local zero-mean pair-correlation bounds)
  - `LemaAPrimos.lean` (`guloso`, `Bfat_le` — Chebyshev-based prime estimates)
  - `LemaA.lean` (`lema_A_explicito`, `lema_A`, `lema_A_telegrafo` — explicit bound yielding $\mathrm{RMS} \le C\,W^{1-1/512}(\log W)^{46}$ and asymptotic equidistribution)
- `lema_b_coagulacao/CoagulacaoX0.lean` — Complete Lean 4 formalization of the **$x = 0$ obstructions and coagulation-energy theorems** (708 lines, Lean 4.32.0 + Mathlib v4.32.0, zero `sorry`, zero warnings, standard axioms only):
  - CRT scale clash (`theta_ge_quarto`, `teto_crt_em_x0`, `conflito_escalas_crt`)
  - Local $L^1$ obstruction (`soma_hp_zero`, `norma_L1_hp_eq_quatro`)
  - Prime-by-prime telegraph contraction (`contracao_telegrafo`, `contracao_telegrafo_abs`)
  - Arithmetic kill isolation modulo 6 (`coprimo6_iff_dvd6`, `abates_isolados_mod6`)
  - Discrete Smoluchowski gap-coagulation energy (`energia_fusao_isolada`, `energia_fusao_isolada_mono`)
  - Cauchy–Schwarz survivor floor (`cota_cauchy_schwarz_lacunas`, `nao_gelificacao_implica_sobrevivente`)
  - Discrete Gronwall non-gelification criterion (`gronwall_energia`, `criterio_nao_gelificacao`)
  - Exact BBGKY–Buchstab factorization (`fatoracao_bbgky`, `buchstab_telescopica`)
- `lema_b_fraco/` — Complete Lean 4 formalization of **partial Lemma B up to $\theta < 1/2$ and rough $P_4$ corollary** (2 modules, 1,221 lines, Lean 4.36.0 + `PaperLib` v4.36.0 commit `73c76b4`, zero `sorry`, zero `@[megatheorem]`, standard axioms only):
  - `LemaBFraco.lean` (465 lines — `lema_B_fraco`: effective 2D $\beta$-sieve proving $S(z^c) \neq \emptyset$ for an effective $c > 0$)
  - `LemaBMeio.lean` (756 lines — `lema_B_meio`: asymmetric Rosser–Iwaniec linear sieve + Bombieri–Vinogradov proving $S(z^\theta) \neq \emptyset$ with $n - 1$ prime for every $\theta < 1/2$, ineffective via Siegel's theorem; `lema_B_P4`: formal corollary giving $p \in (z, z^2 - 2)$ prime with $6 \mid p+1$, $P^-(p+2) > z^\theta$, and $\Omega(p+2) \le 4$ for every $\theta \in (2/5, 1/2)$)
  - `compila.sh` — Verification script against a local `PaperLib` v4.36.0 checkout.
- `scripts/verifica_fronteira_v2.py` — Reproducible Python verification of Table 2 (1-step Buchstab + Chen–Iwaniec switching across BV $1/2$, BFI $4/7$, Maynard $7/12$, hypothetical $66/107$ and $2/3$), Table 3 (reconciled $x = 0$ coagulation diagnostics at $z = 300, 1000$), and the 2D sieving limits ($\beta_2^{\mathrm{Iw}}$, $\nu_2$, and DHR $\beta_2$).

## Verification Summary

All **9 Lean 4 modules (4,275 lines)** compile cleanly with exit code `0`, zero `sorry`, zero `@[megatheorem]` axioms, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Related Work

- Prior Haar-wavelet wheel reduction: [`LeonardoArzeno/dc-transfer-haar-wheel`](https://github.com/LeonardoArzeno/dc-transfer-haar-wheel), DOI: [10.5281/zenodo.24936649](https://doi.org/10.5281/zenodo.24936649).

## Zenodo records and commits

Each Zenodo record below corresponds to the source state of the commit next to it.

| Zenodo record | Commit |
|---|---|
| [10.5281/zenodo.24960068](https://doi.org/10.5281/zenodo.24960068) (Paper 15 v2.0.0) | [`299e3210ec29120de1a7d4ff2668b447cf3baba1`](https://github.com/LeonardoArzeno/lemma-a-wheel-coagulation-x0/tree/299e3210ec29120de1a7d4ff2668b447cf3baba1) (tag `v2.0.0`) |
| [10.5281/zenodo.24946083](https://doi.org/10.5281/zenodo.24946083) (Paper 15 v1.0.1) | [`6618a41978cc6fa892804be44e70e31e653f43d6`](https://github.com/LeonardoArzeno/lemma-a-wheel-coagulation-x0/tree/6618a41978cc6fa892804be44e70e31e653f43d6) (tag `v1.0.1`) |
