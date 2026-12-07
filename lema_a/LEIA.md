# Lema A em Lean (07/12/2026)

Pedido: "crie o lean do A", referindo-se ao Lema A do handoff do neon
(`costura_adelica\HANDOFF_CLAUDE_OPUS_2026-12-07.md`, §4).

Etiquetas: TEOREMA-LEAN, MINHA CONTA.

## Enunciados (TEOREMA-LEAN)

Compilação do zero (`compilacao_limpa.txt`):
- os seis módulos dão rc 0;
- não há warnings nem `sorry`;
- só aparecem os axiomas padrão (`propext`, `Classical.choice`, `Quot.sound`);
- são 2.346 linhas, compiladas em 169 s.

**Notação.**
- `M = primorial z` e `W = z²`.
- Um sobrevivente é um `x mod M` com `x² − 1` invertível.
- `Zc M y` é o número de `n < y` que sobrevivem.
- `aW M W x = ∑_{j < W} (−1)^{Zc M (x + j)}`: é o `a_W(x)` do handoff, com `x ∈ [0, 2M)`.

**Teoremas principais** (todos em `LemaA.lean`).
- `lema_A_telegrafo`: para todo `ε > 0` existe `z₀` tal que, para todo `z ≥ z₀`,
  `(1/2M) ∑_{x < 2M} aW(x)² ≤ ε W²`. Isto é, `RMS_x(a_W) ≤ √ε · W`.
- `lema_A`: a mesma cota para `bloco M W x = ∑_{j<W} (−1)^{#sobreviventes em [x, x+j)}`, com a média tomada sobre `ZMod M`.
  - `aW_eq` dá `aW = ±bloco`.
  - `soma_aW_sq` faz a passagem de `[0, 2M)` para `ZMod M`.
- `lema_A_explicito`: com `t = ⌊log₄ z⌋/128 ≥ 3`,
  `∑_{x mod M} bloco(x)² ≤ M W² (142 + 8 · 35 e^{138} (128(t+1))^{92}) / 4^t`.

## Os passos

| Passo | Arquivo | Teorema |
|---|---|---|
| 1 (blocos de tamanho `H`) | `LemaARoda.lean` | `passo1` |
| 2 (segundo momento) | `LemaARoda.lean` | `passo2`: `∑ bloco_H² ≤ 2H ∑_{d<H} \|corr d\|` |
| 3 (descascamento CRT, fórmula exata) | `LemaACRT.lean` | `passo3`: `corr(M₀Q, h) = Q ∑_y F_Q(cont M₀ y h)` |
| 4 (moeda) | `LemaAMoeda.lean` | `passo4`: `\|F_Q(n+1)\| ≤ \|1 − 2∏(1 − 2/q)\| + 16n ∑ 1/(q(q − 2n))` |
| 5 (janelas vazias) | `LemaAVariancia.lean` | `passo5`: `#{y : janela vazia} ≤ 2 M₀ B / h` |
| primos | `LemaAPrimos.lean` | `prod_primos_le_meio`, `guloso`, `soma_inv_primos_le`, `Bfat_le` |
| montagem | `LemaA.lean` | `cota_corr`, `nucleo`, `lema_A_explicito`, `lema_A`, `lema_A_telegrafo` |

## Onde a prova formal difere do esboço do handoff

- **Passo 4.** A prova condiciona em um único elemento da janela. Os primos que matam os
  demais elementos entram como um conjunto `T` com pesos `w_T`.
  - A identidade é exata (expansão de `∏_q` em subconjuntos, `soma_pesos`, `soma_pesos_marginal`).
  - O termo dos outros elementos fica limitado pela identidade de bolas em caixas, `abs_G_le`:
    `|∑_k C(n,k)(−2)^k (n−k)^t| ≤ n^t`.
  - Não entram Chernoff nem Mertens.
  - O conjunto `Q` é escolhido de forma gulosa (`guloso`), com `∏_{q∈Q}(1 − 2/q) ∈ [1/2 − 1/A, 1/2]`.
- **Passo 5.** A série de pares é escrita como `∏_p (1 + g_p(d))`.
  - Cada fator local `g_p` tem média zero num período (`soma_gp`).
  - As somas incompletas ficam limitadas pela soma do período (`abs_soma_inicial_le`), via CRT (`soma_produto_periodica`).
  - O fator de erro é `Bfat = ∏_p (1 + σ_p)`, com `σ_p ≤ 8p/(p−2)²` para `p ≥ 5`.
  - Não entra a citação de Gallagher.
- **Primos.** As estimativas usam blocos `(4^j, 4^{j+1}]` com `Chebyshev.theta_ge` e
  `Chebyshev.theta_le_log4_mul_x` do Mathlib:
  - `∑_{4^{4t} < p ≤ 4^{128t}} 1/p ≥ (5 log 2 − 1)/(8 log 2)`;
  - `∑_{p ≤ 4^N} 1/p ≤ 6 + 4 log N`.
- **Parâmetros.** `A = 4^{4t}`, `H = 4^{2t}`, `h₀ = 4^t`, com `t = ⌊log₄ z⌋/128`.

## Taxa

MINHA CONTA, a partir de `lema_A_explicito`:
- `4^t ≥ z^{1/128}/16` e `B(t)` é polinomial em `log z`.
- Logo `RMS_x(a_W) ≤ W^{1 − 1/512} (log W)^{46} · C`.
- O enunciado do handoff era `W^{19/20}`; a cota de `lema_A_explicito` dá o expoente `1 − 1/512`.

## Compilar

Na pasta do projeto Gilbreath (Lean 4.32.0 + Mathlib v4.32.0), rode `bash compila_tudo.sh`. O script
compila os seis módulos em ordem e grava os `.olean` em `lema_a\modulos`.
