/-
# Lema A, módulo 3: o Passo 4 (a moeda de um elemento) (07/12/2026)

Provado neste arquivo (álgebra pura sobre `F_Q`, sem probabilidade):
- `abs_prod_sub_prod_le`: `|∏ f − ∏ g| ≤ ∑ |f − g|` para fatores em `[0, 1]`.
- `soma_pesos`, `soma_pesos_marginal`: os pesos `w_T = ∏_{T} c ∏_{Q \ T} (1 − c)` somam 1 e têm
  marginal `c_q`.
- `abs_G_le`: `|∑_{k ≤ n} C(n,k) (-2)^k (n − k)^t| ≤ n^t` (bolas em caixas).
- `passo4`: para `n ≥ 0` e todo `q ∈ Qs` com `2 n + 4 ≤ q`,
  `|F_Q (n + 1)| ≤ |1 − 2 ∏_{q} (1 − 2/q)| + 16 n ∑_{q} 1/(q (q − 2n))`.
-/
import LemaACRT

open Finset

namespace LemaA

theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) (hg0 : ∀ i ∈ s, 0 ≤ g i)
    (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have hs : ∀ {P : ι → Prop}, (∀ i ∈ insert a s, P i) → ∀ i ∈ s, P i :=
      fun h i hi => h i (mem_insert_of_mem hi)
    have ih' := ih (hs hf0) (hs hf1) (hs hg0) (hs hg1)
    have hG0 : 0 ≤ ∏ i ∈ s, g i := prod_nonneg (hs hg0)
    have hG1 : ∏ i ∈ s, g i ≤ 1 := prod_le_one (hs hg0) (hs hg1)
    have hfa0 := hf0 a (mem_insert_self a s)
    have hfa1 := hf1 a (mem_insert_self a s)
    have key : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [key]
    calc |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i|
        ≤ |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| + |(f a - g a) * ∏ i ∈ s, g i| := abs_add_le _ _
      _ = |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * ∑ i ∈ s, |f i - g i| + |f a - g a| * 1 := by
          gcongr
          · rw [abs_of_nonneg hfa0]; exact hfa1
          · rw [abs_of_nonneg hG0]; exact hG1
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

theorem um_menos_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  have h := abs_prod_sub_prod_le s (fun _ => (1 : ℝ)) (fun i => 1 - x i)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun i hi => by linarith [hx1 i hi])
    (fun i hi => by linarith [hx0 i hi])
  simp only [prod_const_one, sub_sub_cancel] at h
  calc 1 - ∏ i ∈ s, (1 - x i) ≤ |1 - ∏ i ∈ s, (1 - x i)| := le_abs_self _
    _ ≤ ∑ i ∈ s, |x i| := h
    _ = ∑ i ∈ s, x i := sum_congr rfl (fun i hi => abs_of_nonneg (hx0 i hi))

theorem soma_pesos {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    ∑ T ∈ s.powerset, (∏ i ∈ T, c i) * ∏ i ∈ s \ T, (1 - c i) = 1 := by
  rw [← prod_add]
  simp

theorem soma_pesos_marginal {ι : Type*} [DecidableEq ι] (s : Finset ι) (c h : ι → ℝ) :
    ∑ T ∈ s.powerset, (∏ i ∈ T, c i) * (∏ i ∈ s \ T, (1 - c i)) * ∑ i ∈ T, h i =
      ∑ i ∈ s, c i * h i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, sum_insert ha]
    have h1 : ∀ T ∈ s.powerset, (∏ i ∈ T, c i) * (∏ i ∈ insert a s \ T, (1 - c i)) *
        ∑ i ∈ T, h i = (1 - c a) * ((∏ i ∈ T, c i) * (∏ i ∈ s \ T, (1 - c i)) * ∑ i ∈ T, h i) := by
      intro T hT
      rw [mem_powerset] at hT
      have haT : a ∉ T := fun h' => ha (hT h')
      rw [insert_sdiff_of_notMem _ haT, prod_insert (fun h' => ha (mem_sdiff.1 h').1)]
      ring
    have h2 : ∀ T ∈ s.powerset, (∏ i ∈ insert a T, c i) *
        (∏ i ∈ insert a s \ insert a T, (1 - c i)) * ∑ i ∈ insert a T, h i =
        c a * ((∏ i ∈ T, c i) * (∏ i ∈ s \ T, (1 - c i)) * ∑ i ∈ T, h i) +
          c a * h a * ((∏ i ∈ T, c i) * ∏ i ∈ s \ T, (1 - c i)) := by
      intro T hT
      rw [mem_powerset] at hT
      have haT : a ∉ T := fun h' => ha (hT h')
      rw [prod_insert haT, sum_insert haT, insert_sdiff_insert, sdiff_insert_of_notMem ha]
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ih,
      soma_pesos]
    ring

theorem card_funcoes_evitam (n t : ℕ) (K : Finset (Fin n))
    [DecidablePred (fun f : Fin t → Fin n => ∀ b ∈ K, ∀ i, f i ≠ b)] :
    ((univ.filter (fun f : Fin t → Fin n => ∀ b ∈ K, ∀ i, f i ≠ b)).card : ℝ) =
      ((n : ℝ) - K.card) ^ t := by
  classical
  have hfilt : (univ.filter (fun f : Fin t → Fin n => ∀ b ∈ K, ∀ i, f i ≠ b)) =
      Fintype.piFinset (fun _ : Fin t => Kᶜ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro hf i hi
      exact hf (f i) hi i rfl
    · intro hf b hb i e
      exact hf i (e ▸ hb)
  rw [hfilt, Fintype.card_piFinset, prod_const, card_compl]
  have hK : K.card ≤ n := (card_le_univ K).trans_eq (Fintype.card_fin n)
  simp only [card_univ, Fintype.card_fin]
  push_cast [hK]
  ring

/-- Bolas em caixas: `∑_{k ≤ n} C(n,k) (-2)^k (n − k)^t = ∑_{f : Fin t → Fin n} (-1)^{#vazias}`. -/
theorem G_eq (n t : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * ((n : ℝ) - k) ^ t =
      ∑ f : Fin t → Fin n,
        (-1 : ℝ) ^ (univ.filter (fun b : Fin n => ∀ i, f i ≠ b)).card := by
  classical
  symm
  calc ∑ f : Fin t → Fin n, (-1 : ℝ) ^ (univ.filter (fun b : Fin n => ∀ i, f i ≠ b)).card
      = ∑ f : Fin t → Fin n, ∑ K ∈ (univ : Finset (Fin n)).powerset,
          (-2 : ℝ) ^ K.card * (if ∀ b ∈ K, ∀ i, f i ≠ b then 1 else 0) := by
        apply sum_congr rfl
        intro f _
        convert sinal_expansao (univ : Finset (Fin n)) (fun b : Fin n => ∀ i, f i ≠ b)
    _ = ∑ K ∈ (univ : Finset (Fin n)).powerset, ∑ f : Fin t → Fin n,
          (-2 : ℝ) ^ K.card * (if ∀ b ∈ K, ∀ i, f i ≠ b then 1 else 0) := sum_comm
    _ = ∑ K ∈ (univ : Finset (Fin n)).powerset, (-2 : ℝ) ^ K.card * ((n : ℝ) - K.card) ^ t := by
        apply sum_congr rfl
        intro K _
        rw [← mul_sum, sum_boole, card_funcoes_evitam]
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * ((n : ℝ) - k) ^ t := by
        rw [sum_powerset_apply_card (fun k => (-2 : ℝ) ^ k * ((n : ℝ) - k) ^ t), card_univ,
          Fintype.card_fin]
        apply sum_congr rfl
        intro k _
        rw [nsmul_eq_mul]
        ring

theorem abs_G_le (n t : ℕ) :
    |∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * ((n : ℝ) - k) ^ t| ≤ (n : ℝ) ^ t := by
  rw [G_eq]
  calc |∑ f : Fin t → Fin n, (-1 : ℝ) ^ (univ.filter (fun b : Fin n => ∀ i, f i ≠ b)).card|
      ≤ ∑ f : Fin t → Fin n, |(-1 : ℝ) ^ (univ.filter (fun b : Fin n => ∀ i, f i ≠ b)).card| :=
        abs_sum_le_sum_abs _ _
    _ = (n : ℝ) ^ t := by
        simp

/-- Pascal alternado. -/
theorem pascal_alt (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * (-2) ^ k * f k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * (f k - 2 * f (k + 1)) := by
  have hL : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * (-2) ^ k * f k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ (k + 1) * f (k + 1) +
      (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * (-2) ^ (k + 1) * f (k + 1) + f 0) := by
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    ring
  have hM : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * (-2) ^ (k + 1) * f (k + 1) + f 0 =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * f k := by
    have h := sum_range_succ' (fun k => (n.choose k : ℝ) * (-2) ^ k * f k) (n + 1)
    rw [sum_range_succ (fun k => (n.choose k : ℝ) * (-2) ^ k * f k) (n + 1),
      Nat.choose_succ_self] at h
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_mul] at h
    linarith
  rw [hL, hM, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

/-- **Passo 4.** -/
theorem passo4 (Qs : Finset ℕ) (n : ℕ) (hq : ∀ q ∈ Qs, 2 * n + 4 ≤ q) :
    |F Qs (n + 1)| ≤ |1 - 2 * ∏ q ∈ Qs, (1 - 2 / (q : ℝ))| +
      16 * n * ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n)) := by
  classical
  -- notação
  have hqpos : ∀ q ∈ Qs, (0 : ℝ) < q := fun q hq' => by
    have := hq q hq'; exact_mod_cast (show 0 < q by omega)
  have hq2n : ∀ q ∈ Qs, (2 * n + 4 : ℝ) ≤ q := fun q hq' => by exact_mod_cast hq q hq'
  set c : ℕ → ℝ := fun q => 2 * n / q with hc
  set a' : ℕ → ℝ := fun q => 1 - 2 * (n + 1) / q with ha'
  set S : ℝ := ∑ q ∈ Qs, 1 / ((q : ℝ) * ((q : ℝ) - 2 * n)) with hS
  set αQ : ℝ := ∏ q ∈ Qs, (1 - 2 / (q : ℝ)) with hαQ
  clear_value S αQ
  -- passo A: Pascal
  have hA : F Qs (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k *
      (∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q) - 2 * ∏ q ∈ Qs, (1 - 2 * ((k + 1 : ℕ) : ℝ) / q)) := by
    unfold F
    exact pascal_alt n (fun k => ∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q))
  -- passo B: expansão em subconjuntos
  have hB : ∀ k ∈ range (n + 1),
      ∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q) - 2 * ∏ q ∈ Qs, (1 - 2 * ((k + 1 : ℕ) : ℝ) / q) =
        ∑ T ∈ Qs.powerset, (∏ q ∈ T, (2 / (q : ℝ))) * ((n : ℝ) - k) ^ T.card *
          (∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q) := by
    intro k _
    have e1 : ∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q) =
        ∏ q ∈ Qs, (2 * ((n : ℝ) - k) / q + (1 - c q)) := by
      apply prod_congr rfl; intro q _; simp only [hc]; ring
    have e2 : ∏ q ∈ Qs, (1 - 2 * ((k + 1 : ℕ) : ℝ) / q) =
        ∏ q ∈ Qs, (2 * ((n : ℝ) - k) / q + a' q) := by
      apply prod_congr rfl; intro q _; simp only [ha']; push_cast; ring
    rw [e1, e2, prod_add, prod_add, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro T _
    have e3 : ∏ q ∈ T, (2 * ((n : ℝ) - k) / q) = (∏ q ∈ T, (2 / (q : ℝ))) * ((n : ℝ) - k) ^ T.card := by
      rw [← prod_const, ← prod_mul_distrib]
      apply prod_congr rfl; intro q _; ring
    rw [e3]
    ring
  -- passo C/D/E: troca de somas e bolas em caixas
  have hE : |F Qs (n + 1)| ≤ ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) *
      |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| := by
    rw [hA, sum_congr rfl (fun k hk => by rw [hB k hk]), ]
    simp_rw [mul_sum]
    rw [sum_comm]
    calc |∑ T ∈ Qs.powerset, ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k *
            ((∏ q ∈ T, (2 / (q : ℝ))) * ((n : ℝ) - k) ^ T.card *
              (∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q))|
        ≤ ∑ T ∈ Qs.powerset, |∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k *
            ((∏ q ∈ T, (2 / (q : ℝ))) * ((n : ℝ) - k) ^ T.card *
              (∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) *
            |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| := by
          apply sum_le_sum
          intro T hT
          have hfac : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k *
              ((∏ q ∈ T, (2 / (q : ℝ))) * ((n : ℝ) - k) ^ T.card *
                (∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q)) =
              (∏ q ∈ T, (2 / (q : ℝ))) * (∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q) *
                ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * ((n : ℝ) - k) ^ T.card := by
            rw [mul_sum]; apply sum_congr rfl; intro k _; ring
          rw [hfac, abs_mul, abs_mul]
          have hT0 : 0 ≤ ∏ q ∈ T, (2 / (q : ℝ)) := prod_nonneg (fun q hq' => by
            rw [mem_powerset] at hT
            exact div_nonneg (by norm_num) (hqpos q (hT hq')).le)
          rw [abs_of_nonneg hT0]
          have hcT : ∏ q ∈ T, c q = (∏ q ∈ T, (2 / (q : ℝ))) * (n : ℝ) ^ T.card := by
            rw [← prod_const, ← prod_mul_distrib]
            apply prod_congr rfl; intro q _; simp only [hc]; ring
          rw [hcT]
          have hG := abs_G_le n T.card
          calc (∏ q ∈ T, (2 / (q : ℝ))) *
                |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| *
                |∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-2) ^ k * ((n : ℝ) - k) ^ T.card|
              ≤ (∏ q ∈ T, (2 / (q : ℝ))) *
                |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| * (n : ℝ) ^ T.card := by
                gcongr
            _ = (∏ q ∈ T, (2 / (q : ℝ))) * (n : ℝ) ^ T.card *
                |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| := by ring
  -- passo F: cota de cada termo
  have hF : ∀ T ∈ Qs.powerset,
      |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| ≤
        (∏ q ∈ Qs \ T, (1 - c q)) * (|1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ T, 2 / (q : ℝ)) := by
    intro T hT
    rw [mem_powerset] at hT
    have hcq : ∀ q ∈ Qs, (q : ℝ) - 2 * n ≠ 0 := fun q hq' => by linarith [hq2n q hq']
    -- a' q = (1 - c q) * (1 - 2/(q - 2n))
    have ha'fac : ∀ q ∈ Qs, a' q = (1 - c q) * (1 - 2 / ((q : ℝ) - 2 * n)) := by
      intro q hq'
      have h1 : (q : ℝ) ≠ 0 := (hqpos q hq').ne'
      have h2 := hcq q hq'
      simp only [ha', hc]
      field_simp
      ring
    set A := ∏ q ∈ Qs \ T, (1 - c q) with hAdef
    set αT := ∏ q ∈ Qs \ T, (1 - 2 / ((q : ℝ) - 2 * n)) with hαT
    set βT := ∏ q ∈ Qs \ T, (1 - 2 / (q : ℝ)) with hβT
    have hA0 : 0 ≤ A := prod_nonneg (fun q hq' => by
      have hqq := hq2n q (mem_sdiff.1 hq').1
      have hqp := hqpos q (mem_sdiff.1 hq').1
      simp only [hc]
      rw [sub_nonneg, div_le_one hqp]
      linarith)
    have hA'eq : ∏ q ∈ Qs \ T, a' q = A * αT := by
      rw [hAdef, hαT, ← prod_mul_distrib]
      exact prod_congr rfl (fun q hq' => ha'fac q (mem_sdiff.1 hq').1)
    rw [hA'eq, show A - 2 * (A * αT) = A * (1 - 2 * αT) by ring, abs_mul, abs_of_nonneg hA0]
    apply mul_le_mul_of_nonneg_left _ hA0
    -- |1 − 2 αT| ≤ |1 − 2 αQ| + 2 |αT − βT| + 2 |βT − αQ|
    have hfac01 : ∀ q ∈ Qs, 0 ≤ 1 - 2 / (q : ℝ) ∧ 1 - 2 / (q : ℝ) ≤ 1 := fun q hq' => by
      have hqp := hqpos q hq'
      have hqq := hq2n q hq'
      constructor
      · rw [sub_nonneg, div_le_one hqp]; linarith
      · have : 0 ≤ 2 / (q : ℝ) := div_nonneg (by norm_num) hqp.le
        linarith
    have hfac01' : ∀ q ∈ Qs, 0 ≤ 1 - 2 / ((q : ℝ) - 2 * n) ∧ 1 - 2 / ((q : ℝ) - 2 * n) ≤ 1 :=
      fun q hq' => by
      have hqq := hq2n q hq'
      have hpos : 0 < (q : ℝ) - 2 * n := by linarith
      constructor
      · rw [sub_nonneg, div_le_one hpos]; linarith
      · have : 0 ≤ 2 / ((q : ℝ) - 2 * n) := div_nonneg (by norm_num) hpos.le
        linarith
    have h1 : |αT - βT| ≤ 4 * n * S := by
      have := abs_prod_sub_prod_le (Qs \ T) (fun q => 1 - 2 / ((q : ℝ) - 2 * n))
        (fun q => 1 - 2 / (q : ℝ))
        (fun q hq' => (hfac01' q (mem_sdiff.1 hq').1).1)
        (fun q hq' => (hfac01' q (mem_sdiff.1 hq').1).2)
        (fun q hq' => (hfac01 q (mem_sdiff.1 hq').1).1)
        (fun q hq' => (hfac01 q (mem_sdiff.1 hq').1).2)
      refine this.trans ?_
      have hterm : ∀ q ∈ Qs, |1 - 2 / ((q : ℝ) - 2 * n) - (1 - 2 / (q : ℝ))| =
          4 * n * (1 / ((q : ℝ) * ((q : ℝ) - 2 * n))) := by
        intro q hq'
        have hqp := hqpos q hq'
        have hqq := hq2n q hq'
        have hpos : 0 < (q : ℝ) - 2 * n := by linarith
        have : 1 - 2 / ((q : ℝ) - 2 * n) - (1 - 2 / (q : ℝ)) =
            -(4 * n * (1 / ((q : ℝ) * ((q : ℝ) - 2 * n)))) := by
          field_simp
          ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      calc ∑ q ∈ Qs \ T, |1 - 2 / ((q : ℝ) - 2 * n) - (1 - 2 / (q : ℝ))|
          = ∑ q ∈ Qs \ T, 4 * n * (1 / ((q : ℝ) * ((q : ℝ) - 2 * n))) :=
            sum_congr rfl (fun q hq' => hterm q (mem_sdiff.1 hq').1)
        _ ≤ ∑ q ∈ Qs, 4 * n * (1 / ((q : ℝ) * ((q : ℝ) - 2 * n))) := by
            apply sum_le_sum_of_subset_of_nonneg sdiff_subset
            intro q hq' _
            have hqq := hq2n q hq'
            have hpos : 0 < (q : ℝ) - 2 * n := by linarith
            have hqp := hqpos q hq'
            positivity
        _ = 4 * n * S := by rw [hS, mul_sum]
    have h2 : |βT - αQ| ≤ ∑ q ∈ T, 2 / (q : ℝ) := by
      have hsplit : αQ = βT * ∏ q ∈ T, (1 - 2 / (q : ℝ)) := by
        rw [hαQ, hβT, prod_sdiff hT]
      have hβ0 : 0 ≤ βT := prod_nonneg (fun q hq' => (hfac01 q (mem_sdiff.1 hq').1).1)
      have hβ1 : βT ≤ 1 := prod_le_one (fun q hq' => (hfac01 q (mem_sdiff.1 hq').1).1)
        (fun q hq' => (hfac01 q (mem_sdiff.1 hq').1).2)
      have hγ0 : 0 ≤ ∏ q ∈ T, (1 - 2 / (q : ℝ)) := prod_nonneg (fun q hq' => (hfac01 q (hT hq')).1)
      have hγ1 : ∏ q ∈ T, (1 - 2 / (q : ℝ)) ≤ 1 := prod_le_one (fun q hq' => (hfac01 q (hT hq')).1)
        (fun q hq' => (hfac01 q (hT hq')).2)
      have hum := um_menos_prod_le T (fun q => 2 / (q : ℝ))
        (fun q hq' => div_nonneg (by norm_num) (hqpos q (hT hq')).le)
        (fun q hq' => by
          have hqp := hqpos q (hT hq')
          have hqq := hq2n q (hT hq')
          rw [div_le_one hqp]; linarith)
      rw [hsplit, show βT - βT * ∏ q ∈ T, (1 - 2 / (q : ℝ)) =
          βT * (1 - ∏ q ∈ T, (1 - 2 / (q : ℝ))) by ring, abs_of_nonneg (by
          apply mul_nonneg hβ0; linarith)]
      calc βT * (1 - ∏ q ∈ T, (1 - 2 / (q : ℝ))) ≤ 1 * (1 - ∏ q ∈ T, (1 - 2 / (q : ℝ))) := by
            gcongr
        _ ≤ ∑ q ∈ T, 2 / (q : ℝ) := by linarith
    calc |1 - 2 * αT| = |(1 - 2 * αQ) - 2 * (αT - βT) - 2 * (βT - αQ)| := by ring_nf
      _ ≤ |1 - 2 * αQ| + |2 * (αT - βT)| + |2 * (βT - αQ)| := by
          have := abs_sub (1 - 2 * αQ - 2 * (αT - βT)) (2 * (βT - αQ))
          have := abs_sub (1 - 2 * αQ) (2 * (αT - βT))
          linarith
      _ = |1 - 2 * αQ| + 2 * |αT - βT| + 2 * |βT - αQ| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ |1 - 2 * αQ| + 2 * (4 * n * S) + 2 * ∑ q ∈ T, 2 / (q : ℝ) := by gcongr
      _ = |1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ T, 2 / (q : ℝ) := by ring
  -- passo G: média com os pesos
  have hG : ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) *
      |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q| ≤
        |1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ Qs, c q * (2 / (q : ℝ)) := by
    have hc0 : ∀ T ∈ Qs.powerset, 0 ≤ ∏ q ∈ T, c q := fun T hT => prod_nonneg (fun q hq' => by
      rw [mem_powerset] at hT
      simp only [hc]
      exact div_nonneg (by positivity) (hqpos q (hT hq')).le)
    calc ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) *
          |∏ q ∈ Qs \ T, (1 - c q) - 2 * ∏ q ∈ Qs \ T, a' q|
        ≤ ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) * ((∏ q ∈ Qs \ T, (1 - c q)) *
            (|1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ T, 2 / (q : ℝ))) :=
          sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (hF T hT) (hc0 T hT))
      _ = (|1 - 2 * αQ| + 8 * n * S) *
            ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) * ∏ q ∈ Qs \ T, (1 - c q) +
          2 * ∑ T ∈ Qs.powerset, (∏ q ∈ T, c q) * (∏ q ∈ Qs \ T, (1 - c q)) *
            ∑ q ∈ T, 2 / (q : ℝ) := by
          rw [Finset.mul_sum (s := Qs.powerset), Finset.mul_sum (s := Qs.powerset),
            ← sum_add_distrib]
          apply sum_congr rfl; intro T _; ring
      _ = |1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ Qs, c q * (2 / (q : ℝ)) := by
          rw [soma_pesos, soma_pesos_marginal]; ring
  -- fecho
  have hfim : ∑ q ∈ Qs, c q * (2 / (q : ℝ)) ≤ 4 * n * S := by
    rw [hS, mul_sum]
    apply sum_le_sum
    intro q hq'
    have hqp := hqpos q hq'
    have hqq := hq2n q hq'
    have hpos : 0 < (q : ℝ) - 2 * n := by linarith
    simp only [hc]
    rw [show 2 * (n : ℝ) / q * (2 / q) = 4 * n * (1 / ((q : ℝ) * q)) by field_simp; ring]
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc |F Qs (n + 1)| ≤ _ := hE
    _ ≤ |1 - 2 * αQ| + 8 * n * S + 2 * ∑ q ∈ Qs, c q * (2 / (q : ℝ)) := hG
    _ ≤ |1 - 2 * αQ| + 8 * n * S + 2 * (4 * n * S) := by gcongr
    _ = |1 - 2 * αQ| + 16 * n * S := by ring

end LemaA
