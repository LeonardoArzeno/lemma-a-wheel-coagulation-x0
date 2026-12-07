/-
# Lema A, módulo 2: CRT e a fórmula exata do Passo 3 (07/12/2026)

Provado neste arquivo:
- `sob_crt`: para `m, n` coprimos, `x` sobrevive módulo `m n` ⟺ sobrevive módulo `m` e módulo `n`.
- `conta_primo`, `conta_produto`: para um conjunto `K ⊆ [0, h)` sem pares à distância 2 e primos
  `q > h + 2`, `#{w mod ∏ q : w + i sobrevive ∀ i ∈ K} = ∏_q (q − 2 |K|)`.
- `separacao`: com `3 ∣ M₀`, dois sobreviventes `y + i`, `y + j` nunca têm `i = j + 2`.
- `passo3`: `corr (M₀ ∏ q) h = (∏ q) ∑_{y mod M₀} F_Q (cont M₀ y h)`, com
  `F_Q m = ∑_{k ≤ m} C(m,k) (-2)^k ∏_{q} (1 − 2k/q)`.
-/
import LemaARoda

open Finset

namespace LemaA

/-! ## CRT -/

theorem sob_crt {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    Sob (m * n) x ↔
      Sob m (ZMod.chineseRemainder h x).1 ∧ Sob n (ZMod.chineseRemainder h x).2 := by
  unfold Sob
  rw [← MulEquiv.isUnit_map (ZMod.chineseRemainder h) (x := x ^ 2 - 1), Prod.isUnit_iff]
  simp [map_sub, map_pow, map_one]

theorem crt_add_nat {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) (i : ℕ) :
    ZMod.chineseRemainder h (x + i) =
      ((ZMod.chineseRemainder h x).1 + i, (ZMod.chineseRemainder h x).2 + i) := by
  rw [map_add, map_natCast]
  exact Prod.ext (by simp) (by simp)

theorem soma_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ZMod n → ℝ) :
    ∑ x : ZMod (m * n), f (ZMod.chineseRemainder h x).1 (ZMod.chineseRemainder h x).2 =
      ∑ a : ZMod m, ∑ b : ZMod n, f a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ (fun x => rfl)

/-! ## Um primo -/

theorem sob_primo {q : ℕ} [Fact q.Prime] (y : ZMod q) : Sob q y ↔ y ≠ 1 ∧ y ≠ -1 := by
  unfold Sob
  rw [isUnit_iff_ne_zero, show y ^ 2 - 1 = (y - 1) * (y + 1) by ring, mul_ne_zero_iff,
    sub_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun e => h2 (by rw [e]; ring)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun e => h2 (by linear_combination e)⟩

theorem natCast_inj_lt {q a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : ZMod q) = b) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem conta_primo {q h : ℕ} [hqp : Fact q.Prime] (hq : h + 2 < q) (K : Finset ℕ)
    (hK : K ⊆ range h) (hsep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j + 2) :
    ((univ.filter (fun w : ZMod q => ∀ i ∈ K, Sob q (w + i))).card : ℝ) =
      (q : ℝ) - 2 * K.card := by
  set B : Finset (ZMod q) := K.biUnion (fun i => {1 - (i : ZMod q), -1 - (i : ZMod q)}) with hBdef
  have hfilt : univ.filter (fun w : ZMod q => ∀ i ∈ K, Sob q (w + i)) = univ \ B := by
    ext w
    simp only [hBdef, mem_filter, mem_univ, true_and, mem_sdiff, mem_biUnion, mem_insert,
      mem_singleton, not_exists, not_and, sob_primo, eq_sub_iff_add_eq, not_or]
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hlt : ∀ i ∈ K, i < h := fun i hi => mem_range.1 (hK hi)
  have hB : B.card = 2 * K.card := by
    rw [hBdef, card_biUnion]
    · trans ∑ _u ∈ K, 2
      · apply sum_congr rfl
        intro u _
        exact card_pair (by intro e; apply h2; linear_combination e)
      · rw [sum_const, smul_eq_mul, mul_comm]
    · intro i hi j hj hij
      simp only [Function.onFun]
      rw [disjoint_left]
      intro a ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      have hi' := hlt i hi
      have hj' := hlt j hj
      rcases ha with rfl | rfl <;> rcases hb with e | e
      · exact hij (natCast_inj_lt (q := q) (a := i) (b := j) (by omega) (by omega)
          (by linear_combination -e))
      · exact hsep i hi j hj (natCast_inj_lt (q := q) (a := i) (b := j + 2) (by omega) (by omega)
          (by push_cast; linear_combination -e))
      · exact hsep j hj i hi (natCast_inj_lt (q := q) (a := j) (b := i + 2) (by omega) (by omega)
          (by push_cast; linear_combination e))
      · exact hij (natCast_inj_lt (q := q) (a := i) (b := j) (by omega) (by omega)
          (by linear_combination -e))
  have hle : 2 * K.card ≤ q := by
    have := card_le_card (subset_univ B)
    rw [card_univ, ZMod.card] at this
    omega
  rw [hfilt, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hB]
  push_cast [hle]
  ring

/-! ## Produto de primos -/

theorem coprimo_produto {a : ℕ} (ha : a.Prime) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (has : a ∉ s) : a.Coprime (∏ q ∈ s, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes ha (hs q hq)).2 (fun e => has (e ▸ hq))

theorem conta_produto (Qs : Finset ℕ) (hQs : ∀ q ∈ Qs, q.Prime) {h : ℕ}
    (hq : ∀ q ∈ Qs, h + 2 < q) (K : Finset ℕ) (hK : K ⊆ range h)
    (hsep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j + 2) (n : ℕ) [NeZero n] (hn : n = ∏ q ∈ Qs, q) :
    ((univ.filter (fun w : ZMod n => ∀ i ∈ K, Sob n (w + i))).card : ℝ) =
      ∏ q ∈ Qs, ((q : ℝ) - 2 * K.card) := by
  induction Qs using Finset.induction_on generalizing n with
  | empty =>
    simp only [prod_empty] at hn ⊢
    subst hn
    have : univ.filter (fun w : ZMod 1 => ∀ i ∈ K, Sob 1 (w + i)) = univ := by
      ext w
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro i _
      exact isUnit_of_subsingleton _
    rw [this, card_univ, ZMod.card]
    norm_num
  | insert a s ha ih =>
    rw [prod_insert ha] at hn
    rw [prod_insert ha]
    have hap : a.Prime := hQs a (mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hQs q (mem_insert_of_mem hq)
    have hsq : ∀ q ∈ s, h + 2 < q := fun q hq' => hq q (mem_insert_of_mem hq')
    have hcop : a.Coprime (∏ q ∈ s, q) := coprimo_produto hap s hsP ha
    haveI : Fact a.Prime := ⟨hap⟩
    haveI : NeZero a := ⟨hap.ne_zero⟩
    haveI : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.2 (fun q hq => (hsP q hq).ne_zero)⟩
    subst hn
    have ih' := ih hsP hsq (∏ q ∈ s, q) rfl
    have ha' := conta_primo (q := a) (hq a (mem_insert_self a s)) K hK hsep
    rw [← ih', ← ha']
    simp only [card_filter]
    push_cast
    rw [sum_mul_sum]
    set e := ZMod.chineseRemainder hcop
    have hpt : ∀ x : ZMod (a * ∏ q ∈ s, q),
        (if ∀ i ∈ K, Sob (a * ∏ q ∈ s, q) (x + i) then (1 : ℝ) else 0) =
          (if ∀ i ∈ K, Sob a ((e x).1 + i) then (1 : ℝ) else 0) *
            (if ∀ i ∈ K, Sob (∏ q ∈ s, q) ((e x).2 + i) then (1 : ℝ) else 0) := by
      intro x
      have hiff : (∀ i ∈ K, Sob (a * ∏ q ∈ s, q) (x + i)) ↔
          (∀ i ∈ K, Sob a ((e x).1 + i)) ∧ (∀ i ∈ K, Sob (∏ q ∈ s, q) ((e x).2 + i)) := by
        constructor
        · intro hx
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have := (sob_crt hcop (x + i)).1 (hx i hi)
            rw [crt_add_nat] at this
            exact this.1
          · have := (sob_crt hcop (x + i)).1 (hx i hi)
            rw [crt_add_nat] at this
            exact this.2
        · rintro ⟨h1, h2⟩ i hi
          rw [sob_crt hcop, crt_add_nat]
          exact ⟨h1 i hi, h2 i hi⟩
      by_cases h1 : ∀ i ∈ K, Sob a ((e x).1 + i)
      · by_cases h2 : ∀ i ∈ K, Sob (∏ q ∈ s, q) ((e x).2 + i)
        · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
        · rw [if_neg (fun hx => h2 (hiff.1 hx).2), if_neg h2, mul_zero]
      · rw [if_neg (fun hx => h1 (hiff.1 hx).1), if_neg h1, zero_mul]
    rw [sum_congr rfl (fun x _ => hpt x)]
    exact soma_crt hcop (fun u v => (if ∀ i ∈ K, Sob a (u + i) then (1 : ℝ) else 0) *
      (if ∀ i ∈ K, Sob (∏ q ∈ s, q) (v + i) then (1 : ℝ) else 0))

/-! ## Separação pelos múltiplos de 3 -/

theorem sob_tres (a : ZMod 3) (ha : Sob 3 a) : a = 0 := by
  have key : ∀ b : ZMod 3, b ≠ 0 → b ^ 2 - 1 = 0 := by decide
  by_contra hne
  unfold Sob at ha
  rw [key a hne] at ha
  exact not_isUnit_zero ha

theorem separacao {M₀ : ℕ} (h3 : 3 ∣ M₀) (y : ZMod M₀) {i j : ℕ}
    (hi : Sob M₀ (y + i)) (hj : Sob M₀ (y + j)) : i ≠ j + 2 := by
  intro hij
  set ψ := ZMod.castHom h3 (ZMod 3)
  have hi3 : Sob 3 (ψ y + i) := by
    unfold Sob
    simpa [map_sub, map_pow, map_add, map_natCast] using
      (show IsUnit ((y + i : ZMod M₀) ^ 2 - 1) from hi).map ψ
  have hj3 : Sob 3 (ψ y + j) := by
    unfold Sob
    simpa [map_sub, map_pow, map_add, map_natCast] using
      (show IsUnit ((y + j : ZMod M₀) ^ 2 - 1) from hj).map ψ
  have e1 := sob_tres _ hi3
  have e2 := sob_tres _ hj3
  rw [hij] at e1
  push_cast at e1
  have : (2 : ZMod 3) = 0 := by linear_combination e1 - e2
  exact absurd this (by decide)

/-! ## A expansão do sinal -/

theorem sinal_expansao {ι : Type*} [DecidableEq ι] (J : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (-1 : ℝ) ^ (J.filter P).card =
      ∑ K ∈ J.powerset, (-2 : ℝ) ^ K.card * (if ∀ i ∈ K, P i then 1 else 0) := by
  have h1 : (-1 : ℝ) ^ (J.filter P).card = ∏ i ∈ J, (1 + (if P i then (-2 : ℝ) else 0)) := by
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [h1, prod_one_add]
  apply sum_congr rfl
  intro K _
  rw [prod_ite_zero]
  split_ifs <;> simp [prod_const]

/-- `F_Q m = ∑_{k ≤ m} C(m,k) (-2)^k ∏_{q ∈ Qs} (1 − 2k/q)`. -/
noncomputable def F (Qs : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (-2) ^ k * ∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q)

theorem cont_eq_card (n : ℕ) (y : ZMod n) (h : ℕ) :
    cont n y h = ((range h).filter (fun i : ℕ => Sob n (y + i))).card := by
  rw [card_filter]
  rfl

/-- **Passo 3** (fórmula exata do descascamento CRT). -/
theorem passo3 (M₀ : ℕ) [NeZero M₀] (h3 : 3 ∣ M₀) (Qs : Finset ℕ) (hQs : ∀ q ∈ Qs, q.Prime)
    (h : ℕ) (hq : ∀ q ∈ Qs, h + 2 < q) (nQ : ℕ) [NeZero nQ] (hnQ : nQ = ∏ q ∈ Qs, q)
    (hcop : M₀.Coprime nQ) :
    corr (M₀ * nQ) h = (nQ : ℝ) * ∑ y : ZMod M₀, F Qs (cont M₀ y h) := by
  set e := ZMod.chineseRemainder hcop
  have hcont : ∀ x : ZMod (M₀ * nQ), cont (M₀ * nQ) x h =
      (((range h).filter (fun i : ℕ => Sob M₀ ((e x).1 + i))).filter
        (fun i : ℕ => Sob nQ ((e x).2 + i))).card := by
    intro x
    rw [cont_eq_card, filter_filter]
    congr 1
    apply filter_congr
    intro i _
    rw [sob_crt hcop, crt_add_nat]
  unfold corr
  simp_rw [hcont]
  rw [soma_crt hcop (fun u v => (-1 : ℝ) ^ (((range h).filter (fun i : ℕ => Sob M₀ (u + i))).filter
        (fun i : ℕ => Sob nQ (v + i))).card), mul_sum]
  apply sum_congr rfl
  intro y _
  set J := (range h).filter (fun i : ℕ => Sob M₀ (y + i)) with hJ
  have hJsub : J ⊆ range h := filter_subset _ _
  have hJsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j + 2 := by
    intro i hi j hj
    rw [hJ, mem_filter] at hi hj
    exact separacao h3 y hi.2 hj.2
  simp_rw [sinal_expansao J (fun i : ℕ => Sob nQ (_ + i))]
  rw [sum_comm]
  have hK : ∀ K ∈ J.powerset, ∑ v : ZMod nQ, (-2 : ℝ) ^ K.card *
      (if ∀ i ∈ K, Sob nQ (v + i) then 1 else 0) =
        (-2 : ℝ) ^ K.card * ∏ q ∈ Qs, ((q : ℝ) - 2 * K.card) := by
    intro K hKJ
    rw [mem_powerset] at hKJ
    rw [← mul_sum, ← conta_produto Qs hQs hq K (hKJ.trans hJsub)
      (fun i hi j hj => hJsep i (hKJ hi) j (hKJ hj)) nQ hnQ, card_filter]
    push_cast
    rfl
  rw [sum_congr rfl hK]
  rw [sum_powerset_apply_card (fun k => (-2 : ℝ) ^ k * ∏ q ∈ Qs, ((q : ℝ) - 2 * k)),
    ← cont_eq_card, F, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [nsmul_eq_mul]
  have hprod : ∏ q ∈ Qs, ((q : ℝ) - 2 * k) = (nQ : ℝ) * ∏ q ∈ Qs, (1 - 2 * (k : ℝ) / q) := by
    rw [hnQ]
    push_cast
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro q hqs
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (hQs q hqs).ne_zero
    field_simp
  rw [hprod]
  ring

end LemaA
