/-
# Lema A, módulo 4: o Passo 5 (janelas vazias, segundo momento) (07/12/2026)

`cpar n d = #{y mod n : y e y + d sobrevivem}`; `gp p d = p cpar p d / (cpar p 0)² − 1`;
`σp p = ∑_{k < p} |gp p k|`; `Bfat Ps = ∏_{p ∈ Ps} (1 + σp p)`.

Provado neste arquivo:
- `cpar_produto`: `cpar (∏ Ps) d = ∏_{p ∈ Ps} cpar p d` (CRT).
- `soma_gp`: `∑_{k < p} gp p k = 0`; `σp_le_dois`: `σp p ≤ 2 p`;
  `σp_le_primo`: `σp p ≤ 8 p / (p − 2)²` para `p ≥ 5` primo.
- `soma_S_inicial`: `|∑_{d < L} S d − L| ≤ Bfat Ps − 1`, com `S d = ∏_{p} (1 + gp p d)`.
- `passo5`: com `M₀ = ∏ Ps` (`Ps` primos), para `h ≥ 1`:
  `#{y mod M₀ : cont M₀ y h = 0} ≤ 2 M₀ Bfat Ps / h`.
-/
import LemaAMoeda

open Finset

namespace LemaA

/-! ## Somas periódicas -/

theorem soma_range_zmod (N : ℕ) [NeZero N] (F : ZMod N → ℝ) :
    ∑ k ∈ range N, F k = ∑ x : ZMod N, F x := by
  refine Finset.sum_nbij' (fun k : ℕ => (k : ZMod N)) (fun x : ZMod N => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_cast_of_lt (mem_range.1 hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

theorem periodico_mul {φ : ℕ → ℝ} {P : ℕ} (hφ : ∀ k, φ (k + P) = φ k) (t k : ℕ) :
    φ (t * P + k) = φ k := by
  induction t with
  | zero => simp
  | succ t ih => rw [show (t + 1) * P + k = (t * P + k) + P by ring, hφ, ih]

theorem periodico_mod {φ : ℕ → ℝ} {P : ℕ} (hφ : ∀ k, φ (k + P) = φ k) (k : ℕ) :
    φ k = φ (k % P) := by
  have h : (k / P) * P + k % P = k := by rw [mul_comm]; exact Nat.div_add_mod k P
  rw [← periodico_mul hφ (k / P) (k % P), h]

theorem soma_blocos (φ : ℕ → ℝ) (P : ℕ) (hφ : ∀ k, φ (k + P) = φ k) (q : ℕ) :
    ∑ k ∈ range (q * P), φ k = q * ∑ k ∈ range P, φ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * P = q * P + P by ring, sum_range_add, ih]
    rw [sum_congr rfl (fun k _ => periodico_mul hφ q k)]
    push_cast
    ring

theorem abs_soma_inicial_le (φ : ℕ → ℝ) (P : ℕ) (hP : 0 < P) (hφ : ∀ k, φ (k + P) = φ k)
    (h0 : ∑ k ∈ range P, φ k = 0) (L : ℕ) :
    |∑ k ∈ range L, φ k| ≤ ∑ k ∈ range P, |φ k| := by
  have hL : L = (L / P) * P + L % P := by rw [mul_comm]; exact (Nat.div_add_mod L P).symm
  rw [hL, sum_range_add, soma_blocos φ P hφ, h0, mul_zero, zero_add]
  rw [sum_congr rfl (fun k _ => periodico_mul hφ (L / P) k)]
  calc |∑ k ∈ range (L % P), φ k| ≤ ∑ k ∈ range (L % P), |φ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range P, |φ k| :=
        sum_le_sum_of_subset_of_nonneg
          (range_subset_range.2 (Nat.mod_lt _ hP).le) (fun k _ _ => abs_nonneg _)

theorem crt_soma_periodica {a b : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b)
    (f g : ℕ → ℝ) (hf : ∀ k, f (k + a) = f k) (hg : ∀ k, g (k + b) = g k) :
    ∑ k ∈ range (a * b), f k * g k = (∑ k ∈ range a, f k) * ∑ k ∈ range b, g k := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  set f' : ZMod a → ℝ := fun u => f u.val with hf'def
  set g' : ZMod b → ℝ := fun v => g v.val with hg'def
  have hf' : ∀ k : ℕ, f k = f' (k : ZMod a) := fun k => by
    simp only [hf'def, ZMod.val_natCast]
    exact periodico_mod hf k
  have hg' : ∀ k : ℕ, g k = g' (k : ZMod b) := fun k => by
    simp only [hg'def, ZMod.val_natCast]
    exact periodico_mod hg k
  set e := ZMod.chineseRemainder hab
  calc ∑ k ∈ range (a * b), f k * g k
      = ∑ k ∈ range (a * b), (fun x : ZMod (a * b) => f' (e x).1 * g' (e x).2)
          (k : ZMod (a * b)) := by
        apply sum_congr rfl
        intro k _
        simp only [e, map_natCast, Prod.fst_natCast, Prod.snd_natCast]
        rw [hf', hg']
    _ = ∑ x : ZMod (a * b), f' (e x).1 * g' (e x).2 :=
        soma_range_zmod (a * b) (fun x : ZMod (a * b) => f' (e x).1 * g' (e x).2)
    _ = ∑ u : ZMod a, ∑ v : ZMod b, f' u * g' v := soma_crt hab (fun u v => f' u * g' v)
    _ = (∑ u : ZMod a, f' u) * ∑ v : ZMod b, g' v := by rw [sum_mul_sum]
    _ = (∑ k ∈ range a, f k) * ∑ k ∈ range b, g k := by
        rw [← soma_range_zmod a f', ← soma_range_zmod b g']
        congr 1
        · exact sum_congr rfl (fun k _ => (hf' k).symm)
        · exact sum_congr rfl (fun k _ => (hg' k).symm)

theorem periodico_produto (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ s, ∀ k, f p (k + p) = f p k) (k : ℕ) :
    ∏ p ∈ s, f p (k + ∏ q ∈ s, q) = ∏ p ∈ s, f p k := by
  apply prod_congr rfl
  intro p hp
  obtain ⟨m, hm⟩ : p ∣ ∏ q ∈ s, q := dvd_prod_of_mem _ hp
  rw [hm, show k + p * m = m * p + k by ring]
  exact periodico_mul (hf p hp) m k

theorem soma_produto_periodica (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ T, ∀ k, f p (k + p) = f p k) :
    ∑ k ∈ range (∏ p ∈ T, p), ∏ p ∈ T, f p k = ∏ p ∈ T, ∑ k ∈ range p, f p k := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hT a (mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
    have hsf : ∀ p ∈ s, ∀ k, f p (k + p) = f p k := fun p hp => hf p (mem_insert_of_mem hp)
    rw [prod_insert ha, prod_insert ha]
    simp_rw [prod_insert ha]
    rw [crt_soma_periodica (coprimo_produto hap s hsP ha) hap.pos
      (prod_pos (fun p hp => (hsP p hp).pos)) (f a) (fun k => ∏ p ∈ s, f p k)
      (hf a (mem_insert_self a s)) (periodico_produto s f hsf), ih hsP hsf]

/-! ## Pares de sobreviventes -/

/-- `cpar n d = #{y mod n : y e y + d sobrevivem}` (soma sobre `k < n`). -/
noncomputable def cpar (n d : ℕ) : ℝ :=
  ∑ k ∈ range n, if Sob n (k : ZMod n) ∧ Sob n ((k : ZMod n) + d) then 1 else 0

theorem cpar_eq (n : ℕ) [NeZero n] (d : ℕ) :
    cpar n d = ∑ y : ZMod n, if Sob n y ∧ Sob n (y + d) then 1 else 0 :=
  soma_range_zmod n (fun y => if Sob n y ∧ Sob n (y + d) then 1 else 0)

theorem cpar_nonneg (n d : ℕ) : 0 ≤ cpar n d :=
  sum_nonneg (fun k _ => by split_ifs <;> norm_num)

theorem sob_zero (n : ℕ) : Sob n 0 := by
  unfold Sob
  simp

theorem cpar_crt {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (d : ℕ) :
    cpar (a * b) d = cpar a d * cpar b d := by
  rw [cpar_eq, cpar_eq, cpar_eq, sum_mul_sum,
    ← soma_crt hab (fun u v => (if Sob a u ∧ Sob a (u + d) then (1 : ℝ) else 0) *
      (if Sob b v ∧ Sob b (v + d) then (1 : ℝ) else 0))]
  apply sum_congr rfl
  intro x _
  set e := ZMod.chineseRemainder hab
  have h1 := sob_crt hab x
  have h2 := sob_crt hab (x + d)
  rw [crt_add_nat] at h2
  have hiff : (Sob (a * b) x ∧ Sob (a * b) (x + d)) ↔
      (Sob a (e x).1 ∧ Sob a ((e x).1 + d)) ∧ (Sob b (e x).2 ∧ Sob b ((e x).2 + d)) := by
    rw [h1, h2]
    tauto
  by_cases hA : Sob a (e x).1 ∧ Sob a ((e x).1 + d)
  · by_cases hB : Sob b (e x).2 ∧ Sob b ((e x).2 + d)
    · rw [if_pos (hiff.2 ⟨hA, hB⟩), if_pos hA, if_pos hB, mul_one]
    · rw [if_neg (fun h => hB (hiff.1 h).2), if_neg hB, mul_zero]
  · rw [if_neg (fun h => hA (hiff.1 h).1), if_neg hA, zero_mul]

theorem cpar_produto (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (d : ℕ) :
    cpar (∏ p ∈ Ps, p) d = ∏ p ∈ Ps, cpar p d := by
  induction Ps using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    unfold cpar
    simp only [range_one, sum_singleton]
    rw [if_pos ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩]
  | insert a s ha ih =>
    have hap : a.Prime := hPs a (mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hPs p (mem_insert_of_mem hp)
    haveI : NeZero a := ⟨hap.ne_zero⟩
    haveI : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.2 (fun q hq => (hsP q hq).ne_zero)⟩
    rw [prod_insert ha, prod_insert ha, cpar_crt (coprimo_produto hap s hsP ha), ih hsP]

theorem cpar_periodico (p d : ℕ) : cpar p (d + p) = cpar p d := by
  unfold cpar
  apply sum_congr rfl
  intro k _
  push_cast
  rw [ZMod.natCast_self, add_zero]

theorem cpar_zero_eq (n : ℕ) [NeZero n] :
    cpar n 0 = ∑ y : ZMod n, if Sob n y then 1 else 0 := by
  rw [cpar_eq]
  apply sum_congr rfl
  intro y _
  simp

theorem cpar_zero_pos (n : ℕ) [NeZero n] : 1 ≤ cpar n 0 := by
  rw [cpar_zero_eq]
  calc (1 : ℝ) = if Sob n 0 then 1 else 0 := by rw [if_pos (sob_zero n)]
    _ ≤ ∑ y : ZMod n, if Sob n y then 1 else 0 :=
        single_le_sum (f := fun y => if Sob n y then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) (mem_univ 0)

theorem soma_cpar (p : ℕ) [NeZero p] :
    ∑ d ∈ range p, cpar p d = cpar p 0 ^ 2 := by
  have hy : ∀ y : ZMod p, ∑ d ∈ range p, (if Sob p y ∧ Sob p (y + d) then (1 : ℝ) else 0) =
      (if Sob p y then 1 else 0) * cpar p 0 := by
    intro y
    rw [soma_range_zmod p (fun z => if Sob p y ∧ Sob p (y + z) then (1 : ℝ) else 0)]
    by_cases hy : Sob p y
    · simp only [hy, true_and, if_true, one_mul]
      rw [cpar_zero_eq]
      have h := soma_desloca p (fun z => if Sob p z then (1 : ℝ) else 0) y
      rw [← h]
      apply sum_congr rfl
      intro z _
      rw [add_comm]
    · simp [hy]
  calc ∑ d ∈ range p, cpar p d
      = ∑ d ∈ range p, ∑ y : ZMod p, (if Sob p y ∧ Sob p (y + d) then (1 : ℝ) else 0) :=
        sum_congr rfl (fun d _ => cpar_eq p d)
    _ = ∑ y : ZMod p, ∑ d ∈ range p, (if Sob p y ∧ Sob p (y + d) then (1 : ℝ) else 0) := sum_comm
    _ = ∑ y : ZMod p, (if Sob p y then 1 else 0) * cpar p 0 := sum_congr rfl (fun y _ => hy y)
    _ = cpar p 0 ^ 2 := by rw [← sum_mul, ← cpar_zero_eq, sq]

theorem cpar_primo_zero {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    cpar p 0 = (p : ℝ) - 2 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h := conta_primo (q := p) (h := 1) (by omega) {0} (by simp) (by simp)
  rw [card_singleton, Nat.cast_one, mul_one] at h
  rw [← h, cpar_zero_eq, ← sum_boole]
  congr 1
  funext y
  simp

theorem cpar_primo_ge {p : ℕ} [hp : Fact p.Prime] (_h5 : 5 ≤ p) (d : ℕ) :
    (p : ℝ) - 4 ≤ cpar p d := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [cpar_eq, sum_boole]
  set bad : Finset (ZMod p) := {1, -1, 1 - (d : ZMod p), -1 - (d : ZMod p)} with hbad
  have hsub : univ.filter (fun y : ZMod p => ¬ (Sob p y ∧ Sob p (y + d))) ⊆ bad := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, sob_primo, not_and_or, not_not, hbad,
      mem_insert, mem_singleton] at hy ⊢
    rcases hy with (h | h) | (h | h)
    · left; exact h
    · right; left; exact h
    · right; right; left; linear_combination h
    · right; right; right; linear_combination h
  have hbad4 : bad.card ≤ 4 := by
    rw [hbad]
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p)))
    (fun y : ZMod p => Sob p y ∧ Sob p (y + d))
  rw [card_univ, ZMod.card] at hsplit
  have hle := (card_le_card hsub).trans hbad4
  have : ((univ.filter (fun y : ZMod p => Sob p y ∧ Sob p (y + d))).card : ℝ) ≥ (p : ℝ) - 4 := by
    have : (univ.filter (fun y : ZMod p => Sob p y ∧ Sob p (y + d))).card + 4 ≥ p := by omega
    have h' : (((univ.filter (fun y : ZMod p => Sob p y ∧ Sob p (y + d))).card + 4 : ℕ) : ℝ) ≥ p := by
      exact_mod_cast this
    push_cast at h'
    linarith
  linarith

/-! ## Os fatores locais `gp` -/

noncomputable def gp (p d : ℕ) : ℝ := p * cpar p d / cpar p 0 ^ 2 - 1

noncomputable def σp (p : ℕ) : ℝ := ∑ k ∈ range p, |gp p k|

theorem gp_periodico (p d : ℕ) : gp p (d + p) = gp p d := by
  unfold gp
  rw [cpar_periodico]

theorem soma_gp (p : ℕ) [NeZero p] : ∑ k ∈ range p, gp p k = 0 := by
  unfold gp
  have hc : cpar p 0 ≠ 0 := by linarith [cpar_zero_pos p]
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, soma_cpar, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  field_simp
  ring

theorem σp_le_dois (p : ℕ) [NeZero p] : σp p ≤ 2 * p := by
  unfold σp
  have hc : 0 < cpar p 0 := by linarith [cpar_zero_pos p]
  calc ∑ k ∈ range p, |gp p k| ≤ ∑ k ∈ range p, (p * cpar p k / cpar p 0 ^ 2 + 1) := by
        apply sum_le_sum
        intro k _
        unfold gp
        have h0 : 0 ≤ p * cpar p k / cpar p 0 ^ 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg p) (cpar_nonneg p k)) (sq_nonneg _)
        rw [abs_le]
        constructor <;> linarith
    _ = 2 * p := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, soma_cpar, sum_const, card_range,
          nsmul_eq_mul, mul_one]
        field_simp
        ring

theorem σp_le_primo {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    σp p ≤ 8 * p / ((p : ℝ) - 2) ^ 2 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hc0 := cpar_primo_zero (p := p) h5
  have hpos : 0 < ((p : ℝ) - 2) ^ 2 := by nlinarith
  unfold σp gp
  rw [hc0]
  have hx : ∀ k ∈ range p, |(p : ℝ) * cpar p k / ((p : ℝ) - 2) ^ 2 - 1| ≤
      ((p : ℝ) * cpar p k - ((p : ℝ) - 2) ^ 2 + 8) / ((p : ℝ) - 2) ^ 2 := by
    intro k _
    have hge := cpar_primo_ge (p := p) h5 k
    rw [show (p : ℝ) * cpar p k / ((p : ℝ) - 2) ^ 2 - 1 =
        ((p : ℝ) * cpar p k - ((p : ℝ) - 2) ^ 2) / ((p : ℝ) - 2) ^ 2 by
        rw [sub_div, div_self hpos.ne'],
      abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    have hxlow : (p : ℝ) * cpar p k - ((p : ℝ) - 2) ^ 2 ≥ -4 := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  calc ∑ k ∈ range p, |(p : ℝ) * cpar p k / ((p : ℝ) - 2) ^ 2 - 1|
      ≤ ∑ k ∈ range p, ((p : ℝ) * cpar p k - ((p : ℝ) - 2) ^ 2 + 8) / ((p : ℝ) - 2) ^ 2 :=
        sum_le_sum hx
    _ = 8 * p / ((p : ℝ) - 2) ^ 2 := by
        rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, soma_cpar, hc0, sum_const,
          sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- O fator de erro do Passo 5. -/
noncomputable def Bfat (Ps : Finset ℕ) : ℝ := ∏ p ∈ Ps, (1 + σp p)

theorem σp_nonneg (p : ℕ) : 0 ≤ σp p := sum_nonneg (fun _ _ => abs_nonneg _)

theorem um_le_Bfat (Ps : Finset ℕ) : 1 ≤ Bfat Ps := by
  unfold Bfat
  calc (1 : ℝ) = ∏ _p ∈ Ps, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ Ps, (1 + σp p) :=
        prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [σp_nonneg p])

/-! ## A série de pares `S` e suas somas iniciais -/

theorem soma_S_inicial (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (L : ℕ) :
    |∑ d ∈ range L, ∏ p ∈ Ps, (1 + gp p d) - L| ≤ Bfat Ps - 1 := by
  classical
  have hexp : ∀ d, ∏ p ∈ Ps, (1 + gp p d) = ∑ T ∈ Ps.powerset, ∏ p ∈ T, gp p d :=
    fun d => prod_one_add Ps
  simp_rw [hexp]
  rw [sum_comm, ← add_sum_erase _ _ (empty_mem_powerset Ps)]
  simp only [prod_empty, sum_const, card_range, nsmul_eq_mul, mul_one, add_sub_cancel_left]
  have hB : Bfat Ps - 1 = ∑ T ∈ Ps.powerset.erase ∅, ∏ p ∈ T, σp p := by
    unfold Bfat
    rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset Ps), prod_empty]
    ring
  rw [hB]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro T hT
  rw [mem_erase, mem_powerset] at hT
  have hTP : ∀ p ∈ T, p.Prime := fun p hp => hPs p (hT.2 hp)
  have hper : ∀ k, ∏ p ∈ T, gp p (k + ∏ q ∈ T, q) = ∏ p ∈ T, gp p k :=
    periodico_produto T (fun p d => gp p d) (fun p _ k => gp_periodico p k)
  have hzero : ∑ k ∈ range (∏ q ∈ T, q), ∏ p ∈ T, gp p k = 0 := by
    rw [soma_produto_periodica T hTP (fun p d => gp p d) (fun p _ k => gp_periodico p k)]
    obtain ⟨p₀, hp₀⟩ := nonempty_iff_ne_empty.2 hT.1
    haveI : NeZero p₀ := ⟨(hTP p₀ hp₀).ne_zero⟩
    exact prod_eq_zero hp₀ (soma_gp p₀)
  have habs : ∑ k ∈ range (∏ q ∈ T, q), |∏ p ∈ T, gp p k| = ∏ p ∈ T, σp p := by
    simp_rw [abs_prod]
    exact soma_produto_periodica T hTP (fun p d => |gp p d|)
      (fun p _ k => by simp only [gp_periodico])
  rw [← habs]
  exact abs_soma_inicial_le (fun k => ∏ p ∈ T, gp p k) _ (prod_pos (fun p hp => (hTP p hp).pos))
    hper hzero L

/-! ## Segundo momento e Chebyshev -/

/-- Distância entre índices. -/
def dist' (i j : ℕ) : ℕ := if i ≤ j then j - i else i - j

theorem S_nonneg (Ps : Finset ℕ) (d : ℕ) : 0 ≤ ∏ p ∈ Ps, (1 + gp p d) := by
  apply prod_nonneg
  intro p _
  unfold gp
  have : 0 ≤ p * cpar p d / cpar p 0 ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg p) (cpar_nonneg p d)) (sq_nonneg _)
  linarith

theorem soma_S_quadrado (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (h : ℕ) :
    ∑ i ∈ range h, ∑ j ∈ range h, ∏ p ∈ Ps, (1 + gp p (dist' i j)) ≤
      (h : ℝ) ^ 2 + 2 * h * Bfat Ps := by
  set S : ℕ → ℝ := fun d => ∏ p ∈ Ps, (1 + gp p d) with hS
  have hSi := soma_S_inicial Ps hPs
  have hS0 := S_nonneg Ps
  have hlin : ∀ i ∈ range h, ∑ j ∈ range h, S (dist' i j) ≤ h + 2 * Bfat Ps := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_range_add_sum_Ico _ hi.le]
    have h1 : ∑ j ∈ range i, S (dist' i j) = ∑ k ∈ range i, S (k + 1) := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      unfold dist'
      rw [if_neg (by omega)]
      congr 1
      omega
    have h2 : ∑ j ∈ Ico i h, S (dist' i j) = ∑ k ∈ range (h - i), S k := by
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro k _
      unfold dist'
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, h2]
    have h3 : ∑ k ∈ range i, S (k + 1) ≤ ∑ k ∈ range (i + 1), S k := by
      rw [sum_range_succ' S i]
      linarith [hS0 0]
    have e1 := hSi (i + 1)
    have e2 := hSi (h - i)
    rw [abs_le] at e1 e2
    have hcast : ((h - i : ℕ) : ℝ) = (h : ℝ) - i := by push_cast [hi.le]; ring
    push_cast at e1
    rw [hcast] at e2
    linarith [e1.2, e2.2]
  calc ∑ i ∈ range h, ∑ j ∈ range h, S (dist' i j) ≤ ∑ _i ∈ range h, ((h : ℝ) + 2 * Bfat Ps) :=
        sum_le_sum hlin
    _ = (h : ℝ) ^ 2 + 2 * h * Bfat Ps := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

theorem soma_cont (n : ℕ) [NeZero n] (h : ℕ) :
    ∑ y : ZMod n, (cont n y h : ℝ) = h * cpar n 0 := by
  unfold cont
  push_cast
  rw [sum_comm, cpar_zero_eq]
  have hi : ∀ i : ℕ, ∑ x : ZMod n, (if Sob n (x + (i : ZMod n)) then (1 : ℝ) else 0) =
      ∑ x : ZMod n, (if Sob n x then (1 : ℝ) else 0) :=
    fun i => soma_desloca n (fun y => if Sob n y then (1 : ℝ) else 0) (i : ZMod n)
  rw [sum_congr rfl (fun i _ => hi i), sum_const, card_range, nsmul_eq_mul]

theorem soma_cont_quadrado (n : ℕ) [NeZero n] (h : ℕ) :
    ∑ y : ZMod n, (cont n y h : ℝ) ^ 2 =
      ∑ i ∈ range h, ∑ j ∈ range h, cpar n (dist' i j) := by
  unfold cont
  push_cast
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [cpar_eq]
  unfold dist'
  split_ifs with hij
  · rw [← soma_desloca n (fun y => if Sob n y ∧ Sob n (y + ((j - i : ℕ) : ZMod n)) then (1 : ℝ) else 0)
      (i : ZMod n)]
    apply sum_congr rfl
    intro y _
    have : (y + (i : ZMod n) + ((j - i : ℕ) : ZMod n)) = y + j := by
      rw [Nat.cast_sub hij]; ring
    rw [this]
    by_cases h1 : Sob n (y + i) <;> by_cases h2 : Sob n (y + j) <;> simp [h1, h2]
  · have hji : j ≤ i := by omega
    rw [← soma_desloca n (fun y => if Sob n y ∧ Sob n (y + ((i - j : ℕ) : ZMod n)) then (1 : ℝ) else 0)
      (j : ZMod n)]
    apply sum_congr rfl
    intro y _
    have : (y + (j : ZMod n) + ((i - j : ℕ) : ZMod n)) = y + i := by
      rw [Nat.cast_sub hji]; ring
    rw [this]
    by_cases h1 : Sob n (y + i) <;> by_cases h2 : Sob n (y + j) <;> simp [h1, h2]

/-- A série de pares normalizada é o produto dos fatores locais. -/
theorem S_eq_produto (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (d : ℕ) :
    (∏ p ∈ Ps, (p : ℝ)) * cpar (∏ p ∈ Ps, p) d / cpar (∏ p ∈ Ps, p) 0 ^ 2 =
      ∏ p ∈ Ps, (1 + gp p d) := by
  rw [cpar_produto Ps hPs, cpar_produto Ps hPs, ← prod_pow, ← prod_mul_distrib, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  unfold gp
  ring

/-- **Passo 5.** -/
theorem passo5 (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (M₀ : ℕ) [NeZero M₀]
    (hM₀ : M₀ = ∏ p ∈ Ps, p) (h : ℕ) (hh : 1 ≤ h) :
    ((univ.filter (fun y : ZMod M₀ => cont M₀ y h = 0)).card : ℝ) ≤
      2 * M₀ * Bfat Ps / h := by
  have hc0 : 1 ≤ cpar M₀ 0 := cpar_zero_pos M₀
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set c₀ := cpar M₀ 0 with hc₀
  set N : ZMod M₀ → ℝ := fun y => (cont M₀ y h : ℝ) with hN
  have hM : (M₀ : ℝ) = ∏ p ∈ Ps, (p : ℝ) := by rw [hM₀]; push_cast; rfl
  -- ∑ N = h c₀, ∑ N² = (c₀² / M₀) ∑∑ S
  have hsum : ∑ y : ZMod M₀, N y = h * c₀ := soma_cont M₀ h
  have hsq : ∑ y : ZMod M₀, N y ^ 2 =
      c₀ ^ 2 / M₀ * ∑ i ∈ range h, ∑ j ∈ range h, ∏ p ∈ Ps, (1 + gp p (dist' i j)) := by
    rw [soma_cont_quadrado, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    rw [← S_eq_produto Ps hPs, ← hM₀, ← hM, ← hc₀]
    have hMne : (M₀ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M₀
    have hc0' : c₀ ≠ 0 := by linarith
    field_simp
  -- Chebyshev pontual
  have hpt : ∀ y : ZMod M₀, (if cont M₀ y h = 0 then (1 : ℝ) else 0) * (h * c₀) ^ 2 ≤
      (M₀ * N y - h * c₀) ^ 2 := by
    intro y
    split_ifs with hy
    · simp [hN, hy]
    · rw [zero_mul]; exact sq_nonneg _
  have hcheb : ((univ.filter (fun y : ZMod M₀ => cont M₀ y h = 0)).card : ℝ) * (h * c₀) ^ 2 ≤
      ∑ y : ZMod M₀, (M₀ * N y - h * c₀) ^ 2 := by
    rw [← sum_boole, sum_mul]
    exact sum_le_sum (fun y _ => hpt y)
  have hexp : ∑ y : ZMod M₀, (M₀ * N y - h * c₀) ^ 2 =
      (M₀ : ℝ) ^ 2 * ∑ y : ZMod M₀, N y ^ 2 - 2 * M₀ * (h * c₀) * ∑ y : ZMod M₀, N y +
        M₀ * (h * c₀) ^ 2 := by
    have hcard : ∑ _y : ZMod M₀, ((h : ℝ) * c₀) ^ 2 = M₀ * (h * c₀) ^ 2 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [mul_sum, mul_sum, ← hcard, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  have hSq := soma_S_quadrado Ps hPs h
  have hMpos : (0 : ℝ) < M₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hhc : 0 < (h : ℝ) * c₀ := by positivity
  rw [hexp, hsq, hsum] at hcheb
  -- hcheb : card (h c₀)² ≤ M₀ c₀² ∑∑S − M₀ (h c₀)²
  have hfinal : ((univ.filter (fun y : ZMod M₀ => cont M₀ y h = 0)).card : ℝ) * (h * c₀) ^ 2 ≤
      M₀ * c₀ ^ 2 * (2 * h * Bfat Ps) := by
    have : (M₀ : ℝ) ^ 2 * (c₀ ^ 2 / M₀ *
        ∑ i ∈ range h, ∑ j ∈ range h, ∏ p ∈ Ps, (1 + gp p (dist' i j))) =
        M₀ * c₀ ^ 2 * ∑ i ∈ range h, ∑ j ∈ range h, ∏ p ∈ Ps, (1 + gp p (dist' i j)) := by
      field_simp
    rw [this] at hcheb
    have hc2 : 0 ≤ (M₀ : ℝ) * c₀ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hSq hc2]
  have hden : 0 < (h * c₀) ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have := (le_div_iff₀ hden).2 hfinal
  calc ((univ.filter (fun y : ZMod M₀ => cont M₀ y h = 0)).card : ℝ) * h
      ≤ M₀ * c₀ ^ 2 * (2 * h * Bfat Ps) / (h * c₀) ^ 2 * h := by gcongr
    _ = 2 * M₀ * Bfat Ps := by
        field_simp

end LemaA
