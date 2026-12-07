/-
# Lema A, módulo 1: a roda, o sinal e os passos 1–2 (07/12/2026)

Roda de módulo `n`: os sobreviventes são os `x : ZMod n` com `x ^ 2 - 1` invertível.
`cont n x j` = número de sobreviventes em `x, x + 1, …, x + j - 1`.
`bloco n W x = ∑_{j < W} (-1) ^ cont n x j` (a soma da janela; |bloco| = |a_W(x)| do handoff).
`corr n h = ∑_x (-1) ^ cont n x h`.

Provado neste arquivo:
- `cont_add`, `bloco_add`: aditividade na janela.
- `soma_par`: `∑_x (-1)^{cont x j} (-1)^{cont x j'} = corr (j' - j)` para `j ≤ j'`.
- `passo2`: `∑_x bloco H x ^ 2 ≤ 2 H ∑_{d < H} |corr d|`.
- `passo1`: `∑_x bloco (K H + r) x ^ 2 ≤ (K + 1) (K ∑_x bloco H x ^ 2 + n r ^ 2)`.
-/
import Mathlib

open Finset

namespace LemaA

/-- Sobrevivente da roda de módulo `n`: `x ^ 2 - 1` é invertível em `ZMod n`. -/
def Sob (n : ℕ) (x : ZMod n) : Prop := IsUnit (x ^ 2 - 1)

noncomputable instance (n : ℕ) : DecidablePred (Sob n) := Classical.decPred _

/-- Número de sobreviventes em `x, x + 1, …, x + j - 1`. -/
noncomputable def cont (n : ℕ) (x : ZMod n) (j : ℕ) : ℕ :=
  ∑ i ∈ range j, if Sob n (x + i) then 1 else 0

theorem cont_add (n : ℕ) (x : ZMod n) (j k : ℕ) :
    cont n x (j + k) = cont n x j + cont n (x + j) k := by
  unfold cont
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  push_cast
  rw [add_assoc]

theorem cont_le (n : ℕ) (x : ZMod n) (j : ℕ) : cont n x j ≤ j := by
  unfold cont
  calc ∑ i ∈ range j, (if Sob n (x + i) then 1 else 0) ≤ ∑ _i ∈ range j, 1 :=
        sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = j := by simp

/-- A soma da janela: `bloco n W x = ∑_{j < W} (-1) ^ cont n x j`. -/
noncomputable def bloco (n W : ℕ) (x : ZMod n) : ℝ :=
  ∑ j ∈ range W, (-1 : ℝ) ^ cont n x j

/-- `corr n h = ∑_x (-1) ^ cont n x h`. -/
noncomputable def corr (n : ℕ) [NeZero n] (h : ℕ) : ℝ :=
  ∑ x : ZMod n, (-1 : ℝ) ^ cont n x h

theorem soma_desloca (n : ℕ) [NeZero n] (f : ZMod n → ℝ) (c : ZMod n) :
    ∑ x : ZMod n, f (x + c) = ∑ x : ZMod n, f x :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

theorem sinal_par (n : ℕ) (x : ZMod n) {j j' : ℕ} (hjj : j ≤ j') :
    (-1 : ℝ) ^ cont n x j * (-1) ^ cont n x j' = (-1) ^ cont n (x + j) (j' - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjj
  rw [Nat.add_sub_cancel_left, cont_add, pow_add, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]

theorem soma_par (n : ℕ) [NeZero n] {j j' : ℕ} (hjj : j ≤ j') :
    ∑ x : ZMod n, (-1 : ℝ) ^ cont n x j * (-1) ^ cont n x j' = corr n (j' - j) := by
  simp_rw [sinal_par n _ hjj]
  exact soma_desloca n (fun x => (-1 : ℝ) ^ cont n x (j' - j)) (j : ZMod n)

theorem abs_soma_par (n : ℕ) [NeZero n] (j j' : ℕ) :
    |∑ x : ZMod n, (-1 : ℝ) ^ cont n x j * (-1) ^ cont n x j'| =
      if j ≤ j' then |corr n (j' - j)| else |corr n (j - j')| := by
  split_ifs with h
  · rw [soma_par n h]
  · have h' : j' ≤ j := by omega
    simp_rw [mul_comm ((-1 : ℝ) ^ cont n _ j)]
    rw [soma_par n h']

theorem quadrado_bloco (n H : ℕ) [NeZero n] :
    ∑ x : ZMod n, bloco n H x ^ 2 =
      ∑ j ∈ range H, ∑ j' ∈ range H,
        ∑ x : ZMod n, (-1 : ℝ) ^ cont n x j * (-1) ^ cont n x j' := by
  simp only [bloco, sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

/-- Contagem das distâncias: para `g ≥ 0`, cada `j < H` vê cada distância no máximo duas vezes. -/
theorem soma_distancias (H : ℕ) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (j : ℕ) (hj : j < H) :
    ∑ j' ∈ range H, (if j ≤ j' then g (j' - j) else g (j - j')) ≤
      2 * ∑ d ∈ range H, g d := by
  rw [← sum_range_add_sum_Ico _ hj.le]
  have h1 : ∑ j' ∈ range j, (if j ≤ j' then g (j' - j) else g (j - j')) ≤
      ∑ d ∈ range H, g d := by
    have : ∑ j' ∈ range j, (if j ≤ j' then g (j' - j) else g (j - j')) =
        ∑ k ∈ range j, g (k + 1) := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [if_neg (by omega)]
      congr 1
      omega
    rw [this]
    calc ∑ k ∈ range j, g (k + 1) ≤ ∑ d ∈ range (j + 1), g d := by
          rw [sum_range_succ']
          linarith [hg 0]
      _ ≤ ∑ d ∈ range H, g d :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun d _ _ => hg d)
  have h2 : ∑ j' ∈ Ico j H, (if j ≤ j' then g (j' - j) else g (j - j')) ≤
      ∑ d ∈ range H, g d := by
    rw [sum_Ico_eq_sum_range]
    calc ∑ k ∈ range (H - j), (if j ≤ j + k then g (j + k - j) else g (j - (j + k)))
        = ∑ k ∈ range (H - j), g k := by
          apply sum_congr rfl
          intro k _
          rw [if_pos (by omega), Nat.add_sub_cancel_left]
      _ ≤ ∑ d ∈ range H, g d :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun d _ _ => hg d)
  linarith

/-- **Passo 2.** `∑_x bloco H x ^ 2 ≤ 2 H ∑_{d < H} |corr d|`. -/
theorem passo2 (n H : ℕ) [NeZero n] :
    ∑ x : ZMod n, bloco n H x ^ 2 ≤ 2 * H * ∑ d ∈ range H, |corr n d| := by
  rw [quadrado_bloco]
  calc ∑ j ∈ range H, ∑ j' ∈ range H,
          ∑ x : ZMod n, (-1 : ℝ) ^ cont n x j * (-1) ^ cont n x j'
      ≤ ∑ j ∈ range H, ∑ j' ∈ range H,
          (if j ≤ j' then |corr n (j' - j)| else |corr n (j - j')|) := by
        apply sum_le_sum; intro j _
        apply sum_le_sum; intro j' _
        rw [← abs_soma_par]
        exact le_abs_self _
    _ ≤ ∑ _j ∈ range H, 2 * ∑ d ∈ range H, |corr n d| := by
        apply sum_le_sum
        intro j hj
        exact soma_distancias H (fun d => |corr n d|) (fun d => abs_nonneg _) j (mem_range.1 hj)
    _ = 2 * H * ∑ d ∈ range H, |corr n d| := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

theorem bloco_add (n a b : ℕ) (x : ZMod n) :
    bloco n (a + b) x = bloco n a x + (-1 : ℝ) ^ cont n x a * bloco n b (x + a) := by
  unfold bloco
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [cont_add, pow_add]

theorem bloco_mul (n H K : ℕ) (x : ZMod n) :
    bloco n (K * H) x =
      ∑ i ∈ range K, (-1 : ℝ) ^ cont n x (i * H) * bloco n H (x + (i * H : ℕ)) := by
  induction K with
  | zero => simp [bloco]
  | succ K ih =>
    rw [Nat.succ_mul, bloco_add, ih, sum_range_succ]

theorem abs_bloco_le (n W : ℕ) (x : ZMod n) : |bloco n W x| ≤ W := by
  unfold bloco
  calc |∑ j ∈ range W, (-1 : ℝ) ^ cont n x j| ≤ ∑ j ∈ range W, |(-1 : ℝ) ^ cont n x j| :=
        abs_sum_le_sum_abs _ _
    _ = W := by simp

theorem sq_sinal_mul (c : ℕ) (b : ℝ) : ((-1 : ℝ) ^ c * b) ^ 2 = b ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm c 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Passo 1.** Decomposição da janela `W = K H + r` em `K` blocos de tamanho `H`. -/
theorem passo1 (n H K r : ℕ) [NeZero n] :
    ∑ x : ZMod n, bloco n (K * H + r) x ^ 2 ≤
      (K + 1) * (K * ∑ x : ZMod n, bloco n H x ^ 2 + n * (r : ℝ) ^ 2) := by
  have hpt : ∀ x : ZMod n, bloco n (K * H + r) x ^ 2 ≤
      (K + 1) * (∑ i ∈ range K, bloco n H (x + (i * H : ℕ)) ^ 2 +
        bloco n r (x + (K * H : ℕ)) ^ 2) := by
    intro x
    rw [bloco_add, bloco_mul]
    set u : ℕ → ℝ := fun i => if i < K then
      (-1 : ℝ) ^ cont n x (i * H) * bloco n H (x + (i * H : ℕ))
      else (-1 : ℝ) ^ cont n x (K * H) * bloco n r (x + (K * H : ℕ)) with hu
    have hsum : ∑ i ∈ range K, (-1 : ℝ) ^ cont n x (i * H) * bloco n H (x + (i * H : ℕ)) +
        (-1 : ℝ) ^ cont n x (K * H) * bloco n r (x + (K * H : ℕ)) = ∑ i ∈ range (K + 1), u i := by
      rw [sum_range_succ]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        simp [hu, hi]
      · simp [hu]
    have hsq : ∑ i ∈ range (K + 1), u i ^ 2 =
        ∑ i ∈ range K, bloco n H (x + (i * H : ℕ)) ^ 2 + bloco n r (x + (K * H : ℕ)) ^ 2 := by
      rw [sum_range_succ]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        simp only [hu, if_pos hi]
        exact sq_sinal_mul _ _
      · simp only [hu, lt_irrefl, if_false]
        exact sq_sinal_mul _ _
    rw [hsum, ← hsq]
    have := sq_sum_le_card_mul_sum_sq (s := range (K + 1)) (f := u)
    simpa [card_range] using this
  calc ∑ x : ZMod n, bloco n (K * H + r) x ^ 2
      ≤ ∑ x : ZMod n, (K + 1) * (∑ i ∈ range K, bloco n H (x + (i * H : ℕ)) ^ 2 +
          bloco n r (x + (K * H : ℕ)) ^ 2) := sum_le_sum (fun x _ => hpt x)
    _ = (K + 1) * (∑ i ∈ range K, ∑ x : ZMod n, bloco n H (x + (i * H : ℕ)) ^ 2 +
          ∑ x : ZMod n, bloco n r (x + (K * H : ℕ)) ^ 2) := by
        rw [← mul_sum, sum_add_distrib, sum_comm]
    _ = (K + 1) * (K * ∑ x : ZMod n, bloco n H x ^ 2 + ∑ x : ZMod n, bloco n r x ^ 2) := by
        congr 2
        · rw [sum_congr rfl (fun i _ => soma_desloca n (fun x => bloco n H x ^ 2) _), sum_const,
            card_range, nsmul_eq_mul]
        · exact soma_desloca n (fun x => bloco n r x ^ 2) _
    _ ≤ (K + 1) * (K * ∑ x : ZMod n, bloco n H x ^ 2 + n * (r : ℝ) ^ 2) := by
        gcongr
        calc ∑ x : ZMod n, bloco n r x ^ 2 ≤ ∑ _x : ZMod n, (r : ℝ) ^ 2 := by
              apply sum_le_sum
              intro x _
              have h := abs_bloco_le n r x
              have h0 : 0 ≤ |bloco n r x| := abs_nonneg _
              calc bloco n r x ^ 2 = |bloco n r x| ^ 2 := (sq_abs _).symm
                _ ≤ (r : ℝ) ^ 2 := by gcongr
          _ = n * (r : ℝ) ^ 2 := by
              rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end LemaA
