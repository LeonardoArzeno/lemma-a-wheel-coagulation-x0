/-
# Lema A (planicidade na roda): enunciado final (07/12/2026)

Roda `M = primorial z`. Sobreviventes: `x ∈ ZMod M` com `x² − 1` invertível (`Sob`).
`bloco M W x = ∑_{j < W} (-1)^{cont M x j}`, `cont M x j = #sobreviventes em x, …, x + j − 1`.
`Zc M y = #{n < y : n sobrevive}`, `aW M W x = ∑_{j < W} (-1)^{Zc M (x + j)}` (o `a_W` do handoff).

Provado neste arquivo (axiomas padrão; `#print axioms` no fim):
- `cota_corr`: para `1 ≤ h < H`, `|corr (M₀ nQ) h| ≤ M₀ nQ (2B/h + η₁ + 32H/A)`
  (Passos 3, 4 e 5 juntos; `Q` com primos `> A ≥ 4H + 4`, `|1 − 2∏(1 − 2/q)| ≤ η₁`,
  `Bfat ≤ B`).
- `nucleo`: `∑_x bloco W x² ≤ n W² (4h₀/H + 4(2B/h₀ + η₁ + 32H/A) + 2H/W)` (Passos 1 e 2).
- `Bfat_le_pol`, `erro_tende_zero`, `erro_parametros`: a escolha `A = 4^{4t}`, `H = 4^{2t}`,
  `h₀ = 4^t`, `t = ⌊log₄ z⌋ / 128`, e o erro `≤ (142 + 8 B(t)) / 4^t → 0`.
- `lema_A_explicito`: para `t = ⌊log₄ z⌋ / 128 ≥ 3`,
  `∑_{x mod P(z)} bloco_{z²}(x)² ≤ P(z) (z²)² (142 + 8 · 35 e^{138} (128 (t + 1))^{92}) / 4^t`.
- `lema_A`: `∀ ε > 0, ∃ z₀, ∀ z ≥ z₀, ∑_{x mod P(z)} bloco_{z²}(x)² ≤ ε (z²)² P(z)`.
- `aW_eq`: `aW M W x = (-1)^{Zc M x} · bloco M W x`; `soma_aW_sq`:
  `∑_{x < 2M} aW(x)² = 2 ∑_{x mod M} bloco(x)²`.
- `lema_A_telegrafo`: `∀ ε > 0, ∃ z₀, ∀ z ≥ z₀,
  (1 / 2P(z)) ∑_{x < 2P(z)} a_{z²}(x)² ≤ ε (z²)²`, isto é, `RMS_x(a_W) ≤ √ε · W`.

Módulos importados (todos com rc 0, axiomas padrão): `LemaARoda` (passos 1–2),
`LemaACRT` (passo 3), `LemaAMoeda` (passo 4), `LemaAVariancia` (passo 5),
`LemaAPrimos` (primos em blocos 4-ádicos, a partir de `Chebyshev.theta_ge` e
`Chebyshev.theta_le_log4_mul_x` do Mathlib).

COMO COMPILAR (pasta do projeto Gilbreath, Lean 4.32.0 + Mathlib v4.32.0):
  bash compila_tudo.sh   (compila os seis módulos em ordem; saída em lema_a/modulos)
-/
import LemaAPrimos

open Finset Real Filter Topology

namespace LemaA

instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

theorem F_zero (Qs : Finset ℕ) : F Qs 0 = 1 := by simp [F]

theorem abs_corr_le (n : ℕ) [NeZero n] (d : ℕ) : |corr n d| ≤ n := by
  unfold corr
  calc |∑ x : ZMod n, (-1 : ℝ) ^ cont n x d| ≤ ∑ x : ZMod n, |(-1 : ℝ) ^ cont n x d| :=
        abs_sum_le_sum_abs _ _
    _ = n := by simp [card_univ, ZMod.card]

theorem soma_inv_quadrado (A : ℕ) (hA : 1 ≤ A) (s : Finset ℕ) (hs : ∀ q ∈ s, A < q) :
    ∑ q ∈ s, 1 / ((q : ℝ) * q) ≤ 1 / A := by
  have htel : ∀ m : ℕ, ∑ q ∈ Ioc A (A + m), (1 / ((q : ℝ) - 1) - 1 / q) =
      1 / A - 1 / ((A + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show A + (m + 1) = (A + m) + 1 by ring, sum_Ioc_succ_top (by omega), ih]
      push_cast
      ring
  have key : ∀ q : ℕ, 2 ≤ q → 1 / ((q : ℝ) * q) ≤ 1 / ((q : ℝ) - 1) - 1 / q := by
    intro q hq
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < q := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set m := s.sup id
  have hsub : s ⊆ Ioc A (A + m) := by
    intro q hq
    rw [mem_Ioc]
    refine ⟨hs q hq, ?_⟩
    have := le_sup (f := id) hq
    simp only [id] at this
    omega
  calc ∑ q ∈ s, 1 / ((q : ℝ) * q) ≤ ∑ q ∈ s, (1 / ((q : ℝ) - 1) - 1 / q) :=
        sum_le_sum (fun q hq => key q (by have := hs q hq; omega))
    _ ≤ ∑ q ∈ Ioc A (A + m), (1 / ((q : ℝ) - 1) - 1 / q) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro q hq _
        rw [mem_Ioc] at hq
        have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
        have := key q (by omega)
        have : 0 ≤ 1 / ((q : ℝ) * q) := by positivity
        linarith
    _ = 1 / A - 1 / ((A + m : ℕ) : ℝ) := htel m
    _ ≤ 1 / A := by
        have : 0 ≤ 1 / ((A + m : ℕ) : ℝ) := by positivity
        linarith

/-- Passos 3, 4 e 5 juntos: a correlação de uma janela de tamanho `h`. -/
theorem cota_corr (M₀ nQ : ℕ) [NeZero M₀] [NeZero nQ]
    (Ps Qs : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (hM₀ : M₀ = ∏ p ∈ Ps, p) (h3 : 3 ∈ Ps)
    (hQs : ∀ q ∈ Qs, q.Prime) (hnQ : nQ = ∏ q ∈ Qs, q) (hcop : M₀.Coprime nQ)
    (A H : ℕ) (hAq : ∀ q ∈ Qs, A < q) (hA : 4 * H + 4 ≤ A)
    (η₁ B : ℝ) (hα : |1 - 2 * ∏ q ∈ Qs, (1 - 2 / (q : ℝ))| ≤ η₁) (hB : Bfat Ps ≤ B)
    (h : ℕ) (hh : 1 ≤ h) (hhH : h < H) :
    |corr (M₀ * nQ) h| ≤ ((M₀ * nQ : ℕ) : ℝ) * (2 * B / h + η₁ + 32 * H / A) := by
  have h3M : 3 ∣ M₀ := by rw [hM₀]; exact dvd_prod_of_mem _ h3
  have hq2 : ∀ q ∈ Qs, h + 2 < q := fun q hq => by have := hAq q hq; omega
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans hα
  have hsq : ∑ q ∈ Qs, 1 / ((q : ℝ) * q) ≤ 1 / A := soma_inv_quadrado A (by omega) Qs hAq
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hF : ∀ y : ZMod M₀, |F Qs (cont M₀ y h)| ≤
      (if cont M₀ y h = 0 then (1 : ℝ) else 0) + (η₁ + 32 * H / A) := by
    intro y
    by_cases hy : cont M₀ y h = 0
    · rw [hy, F_zero, if_pos rfl, abs_one]
      have : 0 ≤ 32 * (H : ℝ) / A := by positivity
      linarith
    · rw [if_neg hy, zero_add]
      obtain ⟨n', hn'⟩ : ∃ n', cont M₀ y h = n' + 1 := ⟨cont M₀ y h - 1, by omega⟩
      have hle : cont M₀ y h ≤ h := cont_le M₀ y h
      have hq4 : ∀ q ∈ Qs, 2 * n' + 4 ≤ q := fun q hq => by have := hAq q hq; omega
      rw [hn']
      refine (passo4 Qs n' hq4).trans ?_
      have hterm : ∀ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n')) ≤ 2 * (1 / ((q : ℝ) * q)) := by
        intro q hq
        have hq' : (4 * (n' : ℝ) + 4) ≤ q := by
          exact_mod_cast (show 4 * n' + 4 ≤ q by have := hAq q hq; omega)
        have hpos : (0 : ℝ) < q := by linarith
        have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
        rw [show 2 * (1 / ((q : ℝ) * q)) = 1 / ((q : ℝ) * q / 2) by field_simp]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hn'H : (n' : ℝ) ≤ H := by exact_mod_cast (show n' ≤ H by omega)
      have hsum : ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n')) ≤ 2 * (1 / A) := by
        calc ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n'))
            ≤ ∑ q ∈ Qs, 2 * (1 / ((q : ℝ) * q)) := sum_le_sum hterm
          _ = 2 * ∑ q ∈ Qs, 1 / ((q : ℝ) * q) := by rw [mul_sum]
          _ ≤ 2 * (1 / A) := by gcongr
      have hsum0 : 0 ≤ ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n')) := by
        apply sum_nonneg
        intro q hq
        have hq' : (4 * (n' : ℝ) + 4) ≤ q := by
          exact_mod_cast (show 4 * n' + 4 ≤ q by have := hAq q hq; omega)
        have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      have h16 : 16 * (n' : ℝ) * ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n')) ≤
          16 * H * (2 * (1 / A)) :=
        mul_le_mul (by linarith) hsum hsum0 (by positivity)
      calc |1 - 2 * ∏ q ∈ Qs, (1 - 2 / (q : ℝ))| +
            16 * n' * ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n'))
          ≤ η₁ + 16 * H * (2 * (1 / A)) := add_le_add hα h16
        _ = η₁ + 32 * H / A := by ring
  have hcard0 := passo5 Ps hPs M₀ hM₀ h hh
  have hB0 : 0 ≤ B := le_trans (by linarith [um_le_Bfat Ps]) hB
  rw [passo3 M₀ h3M Qs hQs h hq2 nQ hnQ hcop, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsumF : |∑ y : ZMod M₀, F Qs (cont M₀ y h)| ≤
      M₀ * (2 * B / h + η₁ + 32 * H / A) := by
    calc |∑ y : ZMod M₀, F Qs (cont M₀ y h)| ≤ ∑ y : ZMod M₀, |F Qs (cont M₀ y h)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : ZMod M₀, ((if cont M₀ y h = 0 then (1 : ℝ) else 0) + (η₁ + 32 * H / A)) :=
          sum_le_sum (fun y _ => hF y)
      _ = ((univ.filter (fun y : ZMod M₀ => cont M₀ y h = 0)).card : ℝ) +
            M₀ * (η₁ + 32 * H / A) := by
          rw [sum_add_distrib, sum_boole, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ 2 * M₀ * Bfat Ps / h + M₀ * (η₁ + 32 * H / A) := by gcongr
      _ ≤ 2 * M₀ * B / h + M₀ * (η₁ + 32 * H / A) := by gcongr
      _ = M₀ * (2 * B / h + η₁ + 32 * H / A) := by ring
  calc (nQ : ℝ) * |∑ y : ZMod M₀, F Qs (cont M₀ y h)|
      ≤ nQ * (M₀ * (2 * B / h + η₁ + 32 * H / A)) := by gcongr
    _ = ((M₀ * nQ : ℕ) : ℝ) * (2 * B / h + η₁ + 32 * H / A) := by push_cast; ring

/-- Passos 1 e 2 sobre a cota de cada correlação. -/
theorem nucleo (n M₀ nQ : ℕ) [NeZero n] [NeZero M₀] [NeZero nQ] (hn : n = M₀ * nQ)
    (Ps Qs : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (hM₀ : M₀ = ∏ p ∈ Ps, p) (h3 : 3 ∈ Ps)
    (hQs : ∀ q ∈ Qs, q.Prime) (hnQ : nQ = ∏ q ∈ Qs, q) (hcop : M₀.Coprime nQ)
    (A H h₀ W : ℕ) (hAq : ∀ q ∈ Qs, A < q) (hA : 4 * H + 4 ≤ A) (hh₀ : 1 ≤ h₀)
    (hh₀H : h₀ ≤ H) (hHW : H ≤ W)
    (η₁ B : ℝ) (hα : |1 - 2 * ∏ q ∈ Qs, (1 - 2 / (q : ℝ))| ≤ η₁) (hB : Bfat Ps ≤ B) :
    ∑ x : ZMod n, bloco n W x ^ 2 ≤
      (n : ℝ) * (W : ℝ) ^ 2 *
        (4 * h₀ / H + 4 * (2 * B / h₀ + η₁ + 32 * H / A) + 2 * H / W) := by
  subst hn
  set η : ℝ := 2 * B / h₀ + η₁ + 32 * H / A with hη
  have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans hα
  have hB0 : 0 ≤ B := le_trans (by linarith [um_le_Bfat Ps]) hB
  have hh₀' : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh₀
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast (hh₀.trans hh₀H)
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast ((hh₀.trans hh₀H).trans hHW)
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  set N : ℝ := ((M₀ * nQ : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M₀ * nQ))
  -- soma das correlações
  have hcorr : ∑ d ∈ range H, |corr (M₀ * nQ) d| ≤ N * (h₀ + H * η) := by
    rw [← sum_range_add_sum_Ico _ hh₀H]
    have h1 : ∑ d ∈ range h₀, |corr (M₀ * nQ) d| ≤ h₀ * N := by
      calc ∑ d ∈ range h₀, |corr (M₀ * nQ) d| ≤ ∑ _d ∈ range h₀, N :=
            sum_le_sum (fun d _ => abs_corr_le _ d)
        _ = h₀ * N := by rw [sum_const, card_range, nsmul_eq_mul]
    have h2 : ∑ d ∈ Ico h₀ H, |corr (M₀ * nQ) d| ≤ H * (N * η) := by
      calc ∑ d ∈ Ico h₀ H, |corr (M₀ * nQ) d| ≤ ∑ _d ∈ Ico h₀ H, N * η := by
            apply sum_le_sum
            intro d hd
            rw [mem_Ico] at hd
            refine (cota_corr M₀ nQ Ps Qs hPs hM₀ h3 hQs hnQ hcop A H hAq hA η₁ B hα hB d
              (by omega) hd.2).trans ?_
            rw [← hN]
            apply mul_le_mul_of_nonneg_left _ hN0.le
            rw [hη]
            have hd' : (h₀ : ℝ) ≤ d := by exact_mod_cast hd.1
            have : 2 * B / d ≤ 2 * B / h₀ :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hd'
            linarith
        _ = ((H - h₀ : ℕ) : ℝ) * (N * η) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ H * (N * η) := by
            gcongr
            exact_mod_cast Nat.sub_le H h₀
    calc ∑ d ∈ range h₀, |corr (M₀ * nQ) d| + ∑ d ∈ Ico h₀ H, |corr (M₀ * nQ) d|
        ≤ h₀ * N + H * (N * η) := add_le_add h1 h2
      _ = N * (h₀ + H * η) := by ring
  have hS_H : ∑ x : ZMod (M₀ * nQ), bloco (M₀ * nQ) H x ^ 2 ≤ 2 * H * (N * (h₀ + H * η)) :=
    (passo2 (M₀ * nQ) H).trans (by gcongr)
  -- decomposição W = K H + r
  set K := W / H with hK
  set r := W % H with hr
  have hWKr : K * H + r = W := by rw [hK, hr, mul_comm]; exact Nat.div_add_mod W H
  have h1 := passo1 (M₀ * nQ) H K r
  rw [hWKr] at h1
  have hk0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hkH : (K : ℝ) * H ≤ W := by
    have : K * H ≤ W := by omega
    exact_mod_cast this
  have hrH : (r : ℝ) ≤ H := by
    have : r < H := Nat.mod_lt W (by omega)
    exact_mod_cast this.le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hHW' : (H : ℝ) ≤ W := by exact_mod_cast hHW
  have hk1 : ((K : ℝ) + 1) * H ≤ 2 * W := by nlinarith
  have hHpos : (0 : ℝ) < H := by linarith
  rw [← hN] at h1
  calc ∑ x : ZMod (M₀ * nQ), bloco (M₀ * nQ) W x ^ 2
      ≤ (K + 1) * (K * ∑ x : ZMod (M₀ * nQ), bloco (M₀ * nQ) H x ^ 2 + N * (r : ℝ) ^ 2) := h1
    _ ≤ (K + 1) * (K * (2 * H * (N * (h₀ + H * η))) + N * (H : ℝ) ^ 2) := by
        gcongr
    _ = (K + 1) * ((K * H) * (2 * (N * (h₀ + H * η))) + N * (H : ℝ) ^ 2) := by ring
    _ ≤ (K + 1) * (W * (2 * (N * (h₀ + H * η))) + N * (H : ℝ) ^ 2) := by
        gcongr
    _ = ((K + 1) * H) * ((W * (2 * (N * (h₀ + H * η))) + N * (H : ℝ) ^ 2) / H) := by
        field_simp
    _ ≤ (2 * W) * ((W * (2 * (N * (h₀ + H * η))) + N * (H : ℝ) ^ 2) / H) := by
        gcongr
    _ = N * (W : ℝ) ^ 2 * (4 * h₀ / H + 4 * η + 2 * H / W) := by
        field_simp
        ring

/-- A cota de `Bfat` pelo número de blocos 4-ádicos. -/
theorem Bfat_le_pol (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (z t : ℕ)
    (hPz : ∀ p ∈ Ps, p ≤ z) (ht : Nat.log 4 z < 128 * (t + 1)) :
    Bfat Ps ≤ 35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92 := by
  set N := Nat.log 4 z + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hzN : z < 4 ^ N := Nat.lt_pow_succ_log_self (by norm_num) z
  have hsub : Ps ⊆ primosIoc 0 (4 ^ N) := by
    intro p hp
    rw [mem_primosIoc]
    exact ⟨(hPs p hp).pos, (hPz p hp).trans hzN.le, hPs p hp⟩
  have hS : ∑ p ∈ Ps, (1 / (p : ℝ)) ≤ 6 + 4 * Real.log N :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans
      (soma_inv_primos_le N hN1)
  have hNle : (N : ℝ) ≤ 128 * ((t : ℝ) + 1) := by
    have : N ≤ 128 * (t + 1) := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log (128 * ((t : ℝ) + 1)) := Real.log_le_log hNpos hNle
  have hy : (0 : ℝ) < 128 * ((t : ℝ) + 1) := by positivity
  calc Bfat Ps ≤ 35 * Real.exp (23 * ∑ p ∈ Ps, (1 / (p : ℝ))) := Bfat_le Ps hPs
    _ ≤ 35 * Real.exp (23 * (6 + 4 * Real.log (128 * ((t : ℝ) + 1)))) := by
        gcongr
        linarith
    _ = 35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92 := by
        rw [show 23 * (6 + 4 * Real.log (128 * ((t : ℝ) + 1))) =
            138 + (92 : ℕ) * Real.log (128 * ((t : ℝ) + 1)) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hy]
        ring

/-- O erro total tende a zero. -/
theorem erro_tende_zero :
    Tendsto (fun t : ℕ => (142 + 8 * (35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92)) /
      (4 : ℝ) ^ t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ => ((t : ℝ)) ^ 92 / (4 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 92 (by norm_num)
  have h2 : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ 92 / (4 : ℝ) ^ (t + 1)) atTop (𝓝 0) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun t : ℕ => (1 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4 := (h3.const_mul 142).add (h2.const_mul (8 * (35 * Real.exp 138 * 128 ^ 92) * 4))
  simp only [mul_zero, add_zero] at h4
  refine h4.congr (fun t => ?_)
  push_cast
  rw [pow_succ, div_pow, one_pow]
  field_simp
  ring

theorem params_A4 (t : ℕ) (ht : 1 ≤ t) : 4 * 4 ^ (2 * t) + 4 ≤ 4 ^ (4 * t) := by
  have h16 : 16 ≤ 4 ^ (2 * t) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 4 ^ (4 * t) = 4 ^ (2 * t) * 4 ^ (2 * t) := by ring
  rw [this]
  nlinarith

theorem params_HW (t z : ℕ) (h : 4 ^ (128 * t) ≤ z) : 4 ^ (2 * t) ≤ z ^ 2 := by
  have h1 : 4 ^ (2 * t) ≤ 4 ^ (128 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : z ≤ z ^ 2 := Nat.le_self_pow (by norm_num) z
  omega

theorem alpha_bound (A : ℕ) (α : ℝ) (h1 : 1 / 2 - 1 / (A : ℝ) ≤ α) (h2 : α ≤ 1 / 2) :
    |1 - 2 * α| ≤ 2 / A := by
  have h0 : 0 ≤ 2 / (A : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith [show 2 * (1 / (A : ℝ)) = 2 / A by ring]

theorem erro_parametros (t z : ℕ) (hz : 4 ^ (128 * t) ≤ z) (Bt : ℝ) :
    4 * ((4 ^ t : ℕ) : ℝ) / ((4 ^ (2 * t) : ℕ) : ℝ) +
      4 * (2 * Bt / ((4 ^ t : ℕ) : ℝ) + 2 / ((4 ^ (4 * t) : ℕ) : ℝ) +
        32 * ((4 ^ (2 * t) : ℕ) : ℝ) / ((4 ^ (4 * t) : ℕ) : ℝ)) +
      2 * ((4 ^ (2 * t) : ℕ) : ℝ) / ((z ^ 2 : ℕ) : ℝ) ≤ (142 + 8 * Bt) / (4 : ℝ) ^ t := by
  push_cast
  have hu1 : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hu0 : (0 : ℝ) < (4 : ℝ) ^ t := by linarith
  have e1 : (4 : ℝ) ^ (2 * t) = (4 : ℝ) ^ t * (4 : ℝ) ^ t := by ring
  have e2 : (4 : ℝ) ^ (4 * t) = ((4 : ℝ) ^ t * (4 : ℝ) ^ t) * ((4 : ℝ) ^ t * (4 : ℝ) ^ t) := by
    ring
  have h3 : (4 : ℝ) ^ t * ((4 : ℝ) ^ t * (4 : ℝ) ^ t) ≤ (4 : ℝ) ^ (128 * t) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hz1 : (4 : ℝ) ^ (128 * t) ≤ z := by exact_mod_cast hz
  have hz2 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ z := le_trans (one_le_pow₀ (by norm_num)) hz1
    nlinarith
  have hz' : (4 : ℝ) ^ t * ((4 : ℝ) ^ t * (4 : ℝ) ^ t) ≤ (z : ℝ) ^ 2 := by linarith
  rw [e1, e2]
  generalize (4 : ℝ) ^ t = u at hu1 hu0 hz' ⊢
  have hW0 : 0 < (z : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hz'
  have t1 : 4 * u / (u * u) = 4 / u := by
    rw [div_eq_div_iff (by positivity) hu0.ne']; ring
  have huu : u ≤ u * u := by nlinarith
  have t3 : 2 / (u * u * (u * u)) ≤ 2 / u := by
    apply div_le_div_of_nonneg_left (by norm_num) hu0
    have : u * u ≤ u * u * (u * u) := by
      nlinarith [mul_nonneg (mul_nonneg hu0.le hu0.le) (sub_nonneg.2 (le_trans hu1 huu))]
    linarith
  have t4 : 32 * (u * u) / (u * u * (u * u)) ≤ 32 / u := by
    rw [show 32 * (u * u) / (u * u * (u * u)) = 32 / (u * u) by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
    apply div_le_div_of_nonneg_left (by norm_num) hu0
    nlinarith
  have t5 : 2 * (u * u) / (z : ℝ) ^ 2 ≤ 2 / u := by
    rw [div_le_div_iff₀ hW0 hu0]
    nlinarith
  have hid : 4 / u + 4 * (2 * Bt / u + 2 / u + 32 / u) + 2 / u = (142 + 8 * Bt) / u := by ring
  rw [t1, ← hid]
  gcongr

/-- **Lema A, forma explícita.** Para `t = ⌊log₄ z⌋ / 128 ≥ 3`:
`∑_{x mod P(z)} bloco_{z²}(x)² ≤ P(z) (z²)² (142 + 8 · 35 e^{138} (128 (t + 1))^{92}) / 4^t`. -/
theorem lema_A_explicito (z : ℕ) (ht3 : 3 ≤ Nat.log 4 z / 128) :
    ∑ x : ZMod (primorial z), bloco (primorial z) (z ^ 2) x ^ 2 ≤
      primorial z * ((z : ℝ) ^ 2) ^ 2 *
        ((142 + 8 * (35 * Real.exp 138 * (128 * (((Nat.log 4 z / 128 : ℕ) : ℝ) + 1)) ^ 92)) /
          (4 : ℝ) ^ (Nat.log 4 z / 128)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at ht3
    omega
  set t := Nat.log 4 z / 128 with ht
  have hLt : Nat.log 4 z < 128 * (t + 1) := by omega
  have h128 : 4 ^ (128 * t) ≤ z :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 4 hz0)
  have hA2 : 2 ≤ 4 ^ (4 * t) :=
    (show 2 ≤ 4 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨Qs, hQsub, hαlow, hαup⟩ := guloso (4 ^ (4 * t)) hA2
    (primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)))
    (fun q hq => (mem_primosIoc.1 hq).1) (prod_primos_le_meio t ht3)
  have hQprime : ∀ q ∈ Qs, q.Prime := fun q hq => (mem_primosIoc.1 (hQsub hq)).2.2
  have hQA : ∀ q ∈ Qs, 4 ^ (4 * t) < q := fun q hq => (mem_primosIoc.1 (hQsub hq)).1
  have hQz : Qs ⊆ primosIoc 0 z := by
    intro q hq
    have := mem_primosIoc.1 (hQsub hq)
    rw [mem_primosIoc]
    exact ⟨this.2.2.pos, this.2.1.trans h128, this.2.2⟩
  set Ps := primosIoc 0 z \ Qs with hPs
  have hPprime : ∀ p ∈ Ps, p.Prime := fun p hp =>
    (mem_primosIoc.1 (Finset.mem_sdiff.1 hp).1).2.2
  have hPz : ∀ p ∈ Ps, p ≤ z := fun p hp => (mem_primosIoc.1 (Finset.mem_sdiff.1 hp).1).2.1
  set M₀ := ∏ p ∈ Ps, p with hM₀
  set nQ := ∏ q ∈ Qs, q with hnQ
  haveI : NeZero M₀ := ⟨Finset.prod_ne_zero_iff.2 (fun p hp => (hPprime p hp).ne_zero)⟩
  haveI : NeZero nQ := ⟨Finset.prod_ne_zero_iff.2 (fun q hq => (hQprime q hq).ne_zero)⟩
  have hprim : primorial z = M₀ * nQ := by
    rw [hM₀, hnQ, prod_sdiff hQz]
    unfold primorial primosIoc
    apply prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
  have hcop : M₀.Coprime nQ := by
    rw [hM₀, hnQ]
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Nat.coprime_primes (hPprime p hp) (hQprime q hq)]
    intro e
    rw [hPs, Finset.mem_sdiff] at hp
    exact hp.2 (e ▸ hq)
  have h3 : 3 ∈ Ps := by
    rw [hPs, Finset.mem_sdiff, mem_primosIoc]
    refine ⟨⟨by norm_num, ?_, Nat.prime_three⟩, fun h3Q => ?_⟩
    · have : 4 ^ 1 ≤ 4 ^ (128 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 := hQA 3 h3Q
      have h2 : 4 ^ 1 ≤ 4 ^ (4 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hB := Bfat_le_pol Ps hPprime z t hPz hLt
  have key := nucleo (primorial z) M₀ nQ hprim Ps Qs hPprime hM₀ h3 hQprime hnQ hcop
    (4 ^ (4 * t)) (4 ^ (2 * t)) (4 ^ t) (z ^ 2) hQA (params_A4 t (by omega))
    (Nat.one_le_pow _ _ (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    (params_HW t z h128) (2 / ((4 ^ (4 * t) : ℕ) : ℝ)) _ (alpha_bound _ _ hαlow hαup) hB
  refine key.trans ?_
  have hE := erro_parametros t z h128 (35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92)
  calc ((primorial z : ℕ) : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ 2 *
        (4 * ((4 ^ t : ℕ) : ℝ) / ((4 ^ (2 * t) : ℕ) : ℝ) +
          4 * (2 * (35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92) / ((4 ^ t : ℕ) : ℝ) +
            2 / ((4 ^ (4 * t) : ℕ) : ℝ) +
            32 * ((4 ^ (2 * t) : ℕ) : ℝ) / ((4 ^ (4 * t) : ℕ) : ℝ)) +
          2 * ((4 ^ (2 * t) : ℕ) : ℝ) / ((z ^ 2 : ℕ) : ℝ))
      ≤ ((primorial z : ℕ) : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ 2 *
          ((142 + 8 * (35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92)) / (4 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = primorial z * ((z : ℝ) ^ 2) ^ 2 *
          ((142 + 8 * (35 * Real.exp 138 * (128 * ((t : ℝ) + 1)) ^ 92)) / (4 : ℝ) ^ t) := by
        push_cast; ring

/-- **Lema A.** Para todo `ε > 0` existe `z₀` tal que, para todo `z ≥ z₀`, a média quadrática
das somas de janela `W = z²` na roda `P(z)` é no máximo `ε W²`. -/
theorem lema_A (ε : ℝ) (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
      ∑ x : ZMod (primorial z), bloco (primorial z) (z ^ 2) x ^ 2 ≤
        ε * ((z : ℝ) ^ 2) ^ 2 * primorial z := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((tendsto_order.1 erro_tende_zero).2 ε hε)
  refine ⟨4 ^ (128 * (t₀ + 3)), fun z hz => ?_⟩
  have hLge : 128 * (t₀ + 3) ≤ Nat.log 4 z := Nat.le_log_of_pow_le (by norm_num) hz
  have ht3 : 3 ≤ Nat.log 4 z / 128 := by omega
  have hεt := (ht₀ (Nat.log 4 z / 128) (by omega)).le
  calc ∑ x : ZMod (primorial z), bloco (primorial z) (z ^ 2) x ^ 2
      ≤ primorial z * ((z : ℝ) ^ 2) ^ 2 *
        ((142 + 8 * (35 * Real.exp 138 * (128 * (((Nat.log 4 z / 128 : ℕ) : ℝ) + 1)) ^ 92)) /
          (4 : ℝ) ^ (Nat.log 4 z / 128)) := lema_A_explicito z ht3
    _ ≤ primorial z * ((z : ℝ) ^ 2) ^ 2 * ε := mul_le_mul_of_nonneg_left hεt (by positivity)
    _ = ε * ((z : ℝ) ^ 2) ^ 2 * primorial z := by ring

/-! ## O telégrafo do handoff em `[0, 2M)` -/

/-- `Z_M(y) = #{n < y : n sobrevive módulo M}`. -/
noncomputable def Zc (M y : ℕ) : ℕ := ∑ n ∈ range y, if Sob M (n : ZMod M) then 1 else 0

/-- `a_W(x) = ∑_{j < W} (-1)^{Z_M(x + j)}`. -/
noncomputable def aW (M W x : ℕ) : ℝ := ∑ j ∈ range W, (-1 : ℝ) ^ Zc M (x + j)

theorem Zc_add (M x j : ℕ) : Zc M (x + j) = Zc M x + cont M (x : ZMod M) j := by
  unfold Zc cont
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  push_cast
  rfl

theorem aW_eq (M W x : ℕ) : aW M W x = (-1 : ℝ) ^ Zc M x * bloco M W (x : ZMod M) := by
  unfold aW bloco
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Zc_add, pow_add]

theorem aW_sq (M W x : ℕ) : aW M W x ^ 2 = bloco M W (x : ZMod M) ^ 2 := by
  rw [aW_eq, sq_sinal_mul]

theorem soma_aW_sq (M W : ℕ) [NeZero M] :
    ∑ x ∈ range (2 * M), aW M W x ^ 2 = 2 * ∑ y : ZMod M, bloco M W y ^ 2 := by
  simp_rw [aW_sq]
  rw [two_mul, sum_range_add]
  have h1 : ∑ x ∈ range M, bloco M W (x : ZMod M) ^ 2 = ∑ y : ZMod M, bloco M W y ^ 2 :=
    soma_range_zmod M (fun y => bloco M W y ^ 2)
  have h2 : ∑ x ∈ range M, bloco M W ((M + x : ℕ) : ZMod M) ^ 2 =
      ∑ y : ZMod M, bloco M W y ^ 2 := by
    rw [← h1]
    apply sum_congr rfl
    intro x _
    push_cast
    rw [ZMod.natCast_self, zero_add]
  rw [h1, h2]
  ring

/-- **Lema A no objeto do handoff.** Média de `a_W(x)²` sobre `x ∈ [0, 2M)`, `M = P(z)`,
`W = z²`: para todo `ε > 0`, é no máximo `ε W²` a partir de algum `z₀`. -/
theorem lema_A_telegrafo (ε : ℝ) (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
      (∑ x ∈ range (2 * primorial z), aW (primorial z) (z ^ 2) x ^ 2) / (2 * primorial z) ≤
        ε * ((z : ℝ) ^ 2) ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := lema_A ε hε
  refine ⟨z₀, fun z hz => ?_⟩
  have hM : (0 : ℝ) < primorial z := by exact_mod_cast primorial_pos z
  rw [soma_aW_sq, div_le_iff₀ (by positivity)]
  have := hz₀ z hz
  linarith

end LemaA

#print axioms LemaA.passo3
#print axioms LemaA.passo4
#print axioms LemaA.passo5
#print axioms LemaA.nucleo
#print axioms LemaA.lema_A_explicito
#print axioms LemaA.lema_A
#print axioms LemaA.lema_A_telegrafo
