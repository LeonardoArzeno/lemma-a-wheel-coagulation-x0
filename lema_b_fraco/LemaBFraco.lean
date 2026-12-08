/-
# Lema B fraco em x = 0, pelo Lema Fundamental do crivo da PaperLib (07/12/2026)

O QUE ESTE ARQUIVO PROVA (zero `sorry`; `#print axioms` no fim: propext, Classical.choice, Quot.sound)
  * `lema_B_fraco` : existe c > 0 e z₀ tais que, para todo z ≥ z₀, há n com
        z < n < z²,  6 ∣ n,  e nenhum primo p ≤ z^c divide n² − 1.
    Aqui c = 1/(2u), com u = max 4 (2C), e C é a constante do Lema Fundamental
    (κ = 2, K = K0); C vem de um `∃` e não tem valor numérico explícito neste arquivo.
  * Peças: `rho_mul` (ρ multiplicativa, pelo teorema chinês do resto), `rho_prime` (ρ(p) = 2, p ≥ 5),
    `contagem` (|#{m < N : d ∣ 36m² − 1} − ρ(d)N/d| ≤ ρ(d)), `dimensao` (g = ρ/d tem dimensão 2).

FERRAMENTA EXTERNA
  * `Finset.exists_abs_siftedCard_int_sub_le_rpow` (PaperLib/NumberTheory/Sieve/FundamentalLemma.lean)
  * `Nat.isOneSidedSieveDimension_of_inv_one_sub_le` (PaperLib/NumberTheory/Sieve/AdmissibleBetaSieve.lean)
    google-deepmind/formal-papers, rev v4.36.0.

COMO COMPILAR (WSL, ~/gemeos_paperlib, que já requer PaperLib v4.36.0):
  lake build PaperLib.NumberTheory.Sieve.FundamentalLemma PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve
  lake env lean /mnt/c/Users/Leo/Desktop/rieman/lema_b_fraco/LemaBFraco.lean
-/
import Mathlib
import PaperLib.NumberTheory.Sieve.FundamentalLemma
import PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve

open Finset

namespace LemaBFraco

/-! ## 1. ρ(d) = #{x ∈ ℤ/d : 36x² = 1} -/

/-- Número de raízes de `36 x² = 1` em `ZMod d`. -/
noncomputable def rho (d : ℕ) : ℕ := Nat.card {x : ZMod d // 36 * x ^ 2 = 1}

/-- Densidade local `g(d) = ρ(d)/d`. -/
noncomputable def g (d : ℕ) : ℝ := (rho d : ℝ) / d

theorem rho_one : rho 1 = 1 := by
  unfold rho
  have h : ∀ x : ZMod 1, 36 * x ^ 2 = 1 := fun x => Subsingleton.elim _ _
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, h 0⟩⟩⟩

/-- Multiplicatividade pelo teorema chinês do resto. -/
theorem rho_mul {a b : ℕ} (hab : Nat.Coprime a b) : rho (a * b) = rho a * rho b := by
  unfold rho
  let e := ZMod.chineseRemainder hab
  have : {x : ZMod (a * b) // 36 * x ^ 2 = 1} ≃
      {x : ZMod a // 36 * x ^ 2 = 1} × {y : ZMod b // 36 * y ^ 2 = 1} :=
    { toFun := fun x => ⟨⟨(e x.1).1, by
          have h := congrArg (fun t => (e t).1) x.2
          simpa [map_mul, map_pow, map_ofNat] using h⟩,
        ⟨(e x.1).2, by
          have h := congrArg (fun t => (e t).2) x.2
          simpa [map_mul, map_pow, map_ofNat] using h⟩⟩
      invFun := fun p => ⟨e.symm (p.1.1, p.2.1), by
          apply e.injective
          rw [map_mul, map_pow, map_ofNat, map_one, RingEquiv.apply_symm_apply]
          ext
          · simpa using p.1.2
          · simpa using p.2.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        ext <;> simp }
  rw [Nat.card_congr this, Nat.card_prod]

theorem rho_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : rho p = 2 := by
  unfold rho
  have : Fact p.Prime := ⟨hp⟩
  have hsmall : ∀ k : ℕ, k ∣ 6 → ¬ p ∣ k → (k : ZMod p) ≠ 0 := by
    intro k _ hpk h
    exact hpk ((ZMod.natCast_eq_zero_iff k p).1 h)
  have hp6 : ¬ p ∣ 6 := by
    intro h
    have h' : p ∣ 2 * 3 := by simpa using h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  have hp2 : ¬ p ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have h6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 6 dvd_rfl hp6
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 2 (by norm_num) hp2
  set u : ZMod p := 6⁻¹ with hu
  have hu6 : 6 * u = 1 := mul_inv_cancel₀ h6
  have hne : u ≠ -u := by
    intro h
    have : 2 * u = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h2 h'
    · rw [h'] at hu6; simp at hu6
  have hiff : ∀ x : ZMod p, 36 * x ^ 2 = 1 ↔ x ∈ ({u, -u} : Finset (ZMod p)) := by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h36 : (36 : ZMod p) * u ^ 2 = 1 := by linear_combination (6 * u + 1) * hu6
      have : (x - u) * (x + u) = 0 := by linear_combination u ^ 2 * hx - x ^ 2 * h36
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> linear_combination (6 * u + 1) * hu6
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_pair hne]

/-! ## 2. Contagem em [0, N): erro ≤ ρ(d) -/

/-- `d ∣ 36 m² − 1` lido em `ZMod d`. -/
theorem dvd_iff_zmod (d m : ℕ) :
    (d : ℤ) ∣ 36 * (m : ℤ) ^ 2 - 1 ↔ 36 * ((m : ZMod d)) ^ 2 = 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

/-- Cada classe de resíduo tem `⌊N/d⌋` ou `⌊N/d⌋ + 1` representantes em `[0, N)`. -/
theorem fibra_quase (d N v : ℕ) (hd : 0 < d) :
    |(((range N).filter (fun m => m ≡ v [MOD d])).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (b := N) (r := d) hd v]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (N : ℝ) / d = ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) / d := by
    have hcast : (N : ℝ) = d * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N d).symm
    rw [hcast, add_div, mul_div_cancel_left₀ _ hdR.ne']
  have hr0 : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) / d := by positivity
  have hr1 : ((N % d : ℕ) : ℝ) / d < 1 := by
    rw [div_lt_one hdR]; exact_mod_cast Nat.mod_lt N hd
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem rho_eq_card (d : ℕ) [NeZero d] :
    rho d = ((univ : Finset (ZMod d)).filter (fun x => 36 * x ^ 2 = 1)).card := by
  unfold rho
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem contagem (d N : ℕ) (hd : 0 < d) :
    |(((range N).filter (fun m : ℕ => (d : ℤ) ∣ 36 * (m : ℤ) ^ 2 - 1)).card : ℝ) - g d * N|
      ≤ rho d := by
  haveI : NeZero d := ⟨hd.ne'⟩
  set R := (univ : Finset (ZMod d)).filter (fun x => 36 * x ^ 2 = 1) with hR
  set F := (range N).filter (fun m : ℕ => (d : ℤ) ∣ 36 * (m : ℤ) ^ 2 - 1) with hF
  have hmaps : (F : Set ℕ).MapsTo (fun m : ℕ => (m : ZMod d)) R := by
    intro m hm
    simp only [hF, coe_filter, Set.mem_ofPred_eq] at hm
    simp only [hR, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact (dvd_iff_zmod d m).1 hm.2
  have hfib : F.card = ∑ x ∈ R, (F.filter (fun m : ℕ => (m : ZMod d) = x)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hfx : ∀ x ∈ R, F.filter (fun m : ℕ => (m : ZMod d) = x) =
      (range N).filter (fun m => m ≡ x.val [MOD d]) := by
    intro x hx
    have hx' : 36 * x ^ 2 = 1 := (mem_filter.1 hx).2
    rw [hF, filter_filter]
    apply filter_congr
    intro m _
    have e : (m : ZMod d) = x ↔ m ≡ x.val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    constructor
    · rintro ⟨_, h⟩; exact e.1 h
    · intro h
      have h' := e.2 h
      exact ⟨(dvd_iff_zmod d m).2 (by rw [h']; exact hx'), h'⟩
  have hg : g d * N = ∑ x ∈ R, (N : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul, g, rho_eq_card]
    ring
  rw [rho_eq_card, hfib, hg]
  push_cast
  rw [← sum_sub_distrib]
  calc |∑ x ∈ R, (((F.filter (fun m : ℕ => (m : ZMod d) = x)).card : ℝ) - (N : ℝ) / d)|
      ≤ ∑ x ∈ R, |((F.filter (fun m : ℕ => (m : ZMod d) = x)).card : ℝ) - (N : ℝ) / d| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ R, (1 : ℝ) := by
        apply sum_le_sum
        intro x hx
        rw [hfx x hx]
        exact fibra_quase d N x.val hd
    _ = (R.card : ℝ) := by simp

/-! ## 3. Dimensão 2 do crivo para `g` -/

theorem g_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : g p = 2 / p := by
  rw [g, rho_prime hp hp5]; norm_num

theorem rho_le (d : ℕ) (hd : 0 < d) : rho d ≤ d := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [rho_eq_card]
  calc _ ≤ (univ : Finset (ZMod d)).card := card_le_univ _
    _ = d := by rw [card_univ, ZMod.card]

/-- Constante de dimensão de `isOneSidedSieveDimension_of_inv_one_sub_le` com κ = 2, C = 7. -/
noncomputable def K0 : ℝ := Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 7)

theorem one_le_K0 : 1 ≤ K0 := by
  unfold K0
  apply Real.one_le_exp
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem cota_local {p : ℝ} (hp : 5 ≤ p) : (1 - 2 / p)⁻¹ ≤ 1 + 2 / p + 7 / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hpos : 0 < 1 - 2 / p := by
    rw [sub_pos, div_lt_one hp0]; linarith
  have key : 1 ≤ (1 - 2 / p) * (1 + 2 / p + 7 / p ^ 2) := by
    have e : (1 - 2 / p) * (1 + 2 / p + 7 / p ^ 2) = 1 + (3 * p - 14) / p ^ 3 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (3 * p - 14) / p ^ 3 := div_nonneg (by linarith) (by positivity)
    linarith
  calc (1 - 2 / p)⁻¹ = (1 - 2 / p)⁻¹ * 1 := by ring
    _ ≤ (1 - 2 / p)⁻¹ * ((1 - 2 / p) * (1 + 2 / p + 7 / p ^ 2)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hpos.le)
    _ = 1 + 2 / p + 7 / p ^ 2 := by rw [inv_mul_cancel_left₀ hpos.ne']

theorem dimensao (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    Nat.IsOneSidedSieveDimension (∏ p ∈ S, p) g 2 K0 := by
  have hPF : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
  have hm : Nat.IsMultiplicativeOnDivisors (∏ p ∈ S, p) g := by
    refine ⟨by simp [g, rho_one], fun a b _ _ hab => ?_⟩
    simp only [g, rho_mul hab]
    push_cast
    rw [mul_div_mul_comm]
  have hgp : ∀ p ∈ (∏ p ∈ S, p).primeFactors, 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    rw [hPF] at hp
    obtain ⟨hpr, hp5⟩ := hS p hp
    rw [g_prime hpr hp5]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  have hle : ∀ p ∈ (∏ p ∈ S, p).primeFactors,
      (1 - g p)⁻¹ ≤ 1 + 2 / (p : ℝ) + 7 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [hPF] at hp
    obtain ⟨hpr, hp5⟩ := hS p hp
    rw [g_prime hpr hp5]
    exact cota_local (by exact_mod_cast hp5)
  exact Nat.isOneSidedSieveDimension_of_inv_one_sub_le (κ := 2) (C := 7)
    two_pos (by norm_num) hm hgp hle

/-! ## 4. Lema B fraco -/

/-- `36 m² − 1` é injetiva em `ℕ`. -/
theorem f_inj : Function.Injective (fun m : ℕ => 36 * (m : ℤ) ^ 2 - 1) := by
  intro a b h
  simp only at h
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have : (a : ℤ) = b := by
    apply le_antisymm <;> nlinarith
  exact_mod_cast this

/-- **Lema B fraco (x = 0).** Existe `c > 0` tal que, para todo `z` grande, há `n` com
`z < n < z²`, `6 ∣ n` e `n² − 1` sem fator primo `≤ z^c`. -/
theorem lema_B_fraco : ∃ c : ℝ, 0 < c ∧ ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
    ∃ n : ℕ, z < n ∧ (n : ℝ) < z ^ 2 ∧ 6 ∣ n ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z ^ c → ¬ (p : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
  obtain ⟨C, hC, hFL⟩ :=
    Finset.exists_abs_siftedCard_int_sub_le_rpow (κ := 2) (K := K0) two_pos one_le_K0
  set u : ℝ := max 4 (2 * C) with hu
  have hu4 : 4 ≤ u := le_max_left _ _
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hCu : C * u ^ (-u / 2) ≤ 1 / 2 := by
    have h1 : u ^ (-u / 2) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : C * u⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hu0]
      have : 2 * C ≤ u := le_max_right _ _
      linarith
    calc C * u ^ (-u / 2) ≤ C * u⁻¹ := mul_le_mul_of_nonneg_left h1 hC.le
      _ ≤ 1 / 2 := h2
  set c : ℝ := 1 / (2 * u) with hc
  have hc0 : 0 < c := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := Real.log 2 ^ 2 / K0 with hL
  have hK0 : 0 < K0 := lt_of_lt_of_le one_pos one_le_K0
  have hL0 : 0 < L := by positivity
  refine ⟨c, hc0, max (max 16 ((2 : ℝ) ^ (2 * u))) ((72 / L) ^ ((4 : ℝ) / 3)), ?_⟩
  intro z hz
  have hz16 : 16 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hz2u : (2 : ℝ) ^ (2 * u) ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hzL : (72 / L) ^ ((4 : ℝ) / 3) ≤ z := le_trans (le_max_right _ _) hz
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  set y : ℝ := z ^ c with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hz0 c
  have hy2 : 2 ≤ y := by
    have h := Real.rpow_le_rpow (by positivity) hz2u hc0.le
    rw [← Real.rpow_mul (by norm_num)] at h
    have : 2 * u * c = 1 := by rw [hc]; field_simp
    rw [this, Real.rpow_one] at h
    exact h
  have hyu : y ^ u = z ^ ((1 : ℝ) / 2) := by
    rw [hy, ← Real.rpow_mul hz0.le]
    congr 1
    rw [hc]; field_simp
  have hysq : y ^ 2 ≤ z ^ ((1 : ℝ) / 4) := by
    have e : y ^ 2 = z ^ (c * (2 : ℕ)) := by
      rw [hy, Real.rpow_mul_natCast hz0.le]
    rw [e]
    apply Real.rpow_le_rpow_of_exponent_le hz1
    rw [hc]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- o conjunto de primos do crivo
  set S : Finset ℕ := (Icc 5 ⌊y⌋₊).filter Nat.Prime with hSdef
  have hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := by
    intro p hp
    simp only [hSdef, mem_filter, mem_Icc] at hp
    exact ⟨hp.2, hp.1.1⟩
  have hSy : ∀ p ∈ S, (p : ℝ) ≤ y := by
    intro p hp
    simp only [hSdef, mem_filter, mem_Icc] at hp
    exact le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hy0.le)
  have hdim := dimensao S hS
  have hPF : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
  -- o conjunto A
  set N : ℕ := ⌊z ^ 2 / 6⌋₊ with hN
  let f : ℕ → ℤ := fun m => 36 * (m : ℤ) ^ 2 - 1
  set A : Finset ℤ := (range N).image f with hA
  have hmain := hFL A S (fun p hp => (hS p hp).1) g (N : ℝ) y (Nat.cast_nonneg _) hy2 hdim hSy u hu1
  set Pi : ℝ := ∏ p ∈ S, (1 - g p) with hPi
  set Sf := A.filter (fun a ↦ ∀ p ∈ S, ¬ (p : ℤ) ∣ a) with hSf
  -- resto ≤ z
  have hresto : ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
      |((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) - g d * N| ≤ z := by
    have hterm : ∀ d ∈ (∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
        |((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) - g d * N| ≤ y ^ u := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
      have hcard : (A.filter (fun a ↦ (d : ℤ) ∣ a)).card =
          ((range N).filter (fun m : ℕ => (d : ℤ) ∣ 36 * (m : ℤ) ^ 2 - 1)).card := by
        rw [hA, filter_image, card_image_of_injective _ f_inj]
      rw [hcard]
      calc _ ≤ (rho d : ℝ) := contagem d N hdpos
        _ ≤ d := by exact_mod_cast rho_le d hdpos
        _ ≤ y ^ u := hd.2
    have hcardF : (((∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u)).card : ℝ)
        ≤ y ^ u := by
      have hsub : (∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u) ⊆
          Icc 1 ⌊y ^ u⌋₊ := by
        intro d hd
        rw [mem_filter, Nat.mem_divisors] at hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
        rw [mem_Icc]
        exact ⟨hdpos, Nat.le_floor hd.2⟩
      calc _ ≤ ((Icc 1 ⌊y ^ u⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ = (⌊y ^ u⌋₊ : ℝ) := by simp
        _ ≤ y ^ u := Nat.floor_le (by positivity)
    calc _ ≤ ((∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u)).card • (y ^ u) :=
          sum_le_card_nsmul _ _ _ hterm
      _ = (((∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u)).card : ℝ) * y ^ u := by
          rw [nsmul_eq_mul]
      _ ≤ y ^ u * y ^ u := mul_le_mul_of_nonneg_right hcardF (by positivity)
      _ = z := by
          rw [hyu, ← Real.rpow_add hz0]; norm_num
  -- cota inferior para Π
  have hgpos : ∀ p ∈ S, 0 < 1 - g p := by
    intro p hp
    obtain ⟨hpr, hp5⟩ := hS p hp
    rw [g_prime hpr hp5]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hPi0 : 0 < Pi := prod_pos hgpos
  have hPi : L / z ^ ((1 : ℝ) / 4) ≤ Pi := by
    have hd := hdim.2.2.2.2 (w := 2) (z := y + 1) le_rfl (by linarith)
    rw [hPF] at hd
    have hfilt : S.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < y + 1) = S := by
      apply filter_true_of_mem
      intro p hp
      have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      exact ⟨by linarith, by linarith [hSy p hp]⟩
    rw [hfilt, prod_inv_distrib, Real.rpow_two] at hd
    have hlog : Real.log (y + 1) ≤ y := by
      have := Real.log_le_sub_one_of_pos (show 0 < y + 1 by linarith); linarith
    have hlog0 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
    have hM : K0 * (Real.log (y + 1) / Real.log 2) ^ 2 ≤ K0 * (y / Real.log 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hK0.le
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right hlog hlog2.le
    have hinv : Pi⁻¹ ≤ K0 * (y / Real.log 2) ^ 2 := le_trans hd hM
    have hMpos : 0 < K0 * (y / Real.log 2) ^ 2 := by positivity
    have h1 : (K0 * (y / Real.log 2) ^ 2)⁻¹ ≤ Pi := (inv_le_comm₀ hPi0 hMpos).1 hinv
    have h2 : (K0 * (y / Real.log 2) ^ 2)⁻¹ = L / y ^ 2 := by
      rw [hL]; field_simp
    rw [h2] at h1
    calc L / z ^ ((1 : ℝ) / 4) ≤ L / y ^ 2 :=
          div_le_div_of_nonneg_left hL0.le (by positivity) hysq
      _ ≤ Pi := h1
  -- contagem dos sobreviventes
  have hNz : z ^ 2 / 12 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (z ^ 2 / 6)
    rw [← hN] at this
    nlinarith
  set a4 : ℝ := z ^ ((1 : ℝ) / 4) with ha4
  set b4 : ℝ := z ^ ((3 : ℝ) / 4) with hb4
  have ha4pos : 0 < a4 := Real.rpow_pos_of_pos hz0 _
  have hab : a4 * b4 = z := by
    rw [ha4, hb4, ← Real.rpow_add hz0]; norm_num
  have hb4L : 72 / L ≤ b4 := by
    have h := Real.rpow_le_rpow (by positivity) hzL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hNPi : 6 * z ≤ (N : ℝ) * Pi := by
    calc 6 * z = z * (72 / L) * L / 12 := by field_simp; ring
      _ ≤ z * b4 * L / 12 := by gcongr
      _ = z ^ 2 / 12 * (L / a4) := by
          field_simp
          rw [← hab]; ring
      _ ≤ (N : ℝ) * Pi := by
          apply mul_le_mul hNz hPi (by positivity) (by positivity)
  have hSfcard : 2 * z ≤ (Sf.card : ℝ) := by
    have h := (abs_le.1 hmain).1
    have : C * u ^ (-u / 2) * (N : ℝ) * Pi ≤ (1 / 2) * ((N : ℝ) * Pi) := by
      have hNP : 0 ≤ (N : ℝ) * Pi := by positivity
      calc C * u ^ (-u / 2) * (N : ℝ) * Pi = (C * u ^ (-u / 2)) * ((N : ℝ) * Pi) := by ring
        _ ≤ (1 / 2) * ((N : ℝ) * Pi) := mul_le_mul_of_nonneg_right hCu hNP
    linarith
  -- pombal: algum sobrevivente tem 6m > z
  set Small : Finset ℤ := (range (⌊z / 6⌋₊ + 1)).image f with hSmall
  have hSmallcard : (Small.card : ℝ) ≤ z / 6 + 1 := by
    calc (Small.card : ℝ) ≤ ((range (⌊z / 6⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast card_image_le
      _ = (⌊z / 6⌋₊ : ℝ) + 1 := by simp
      _ ≤ z / 6 + 1 := by linarith [Nat.floor_le (show 0 ≤ z / 6 by positivity)]
  have hlt : Small.card < Sf.card := by
    have : (Small.card : ℝ) < Sf.card := by linarith
    exact_mod_cast this
  obtain ⟨a, haSf, haSmall⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [hSf, mem_filter] at haSf
  obtain ⟨haA, hasieve⟩ := haSf
  rw [hA, mem_image] at haA
  obtain ⟨m, hmN, rfl⟩ := haA
  have hm_big : z / 6 < m := by
    have : ⌊z / 6⌋₊ < m := by
      by_contra hcon
      push Not at hcon
      exact haSmall (mem_image.2 ⟨m, mem_range.2 (by omega), rfl⟩)
    exact Nat.lt_of_floor_lt this
  have hm_small : (m : ℝ) < z ^ 2 / 6 := by
    have h1 : (m : ℝ) < N := by exact_mod_cast mem_range.1 hmN
    exact lt_of_lt_of_le h1 (Nat.floor_le (by positivity))
  refine ⟨6 * m, by push_cast; linarith, by push_cast; linarith, dvd_mul_right 6 m, ?_⟩
  intro p hp hpz
  have hfm : ((6 * m : ℕ) : ℤ) ^ 2 - 1 = 36 * (m : ℤ) ^ 2 - 1 := by push_cast; ring
  rw [hfm]
  by_cases hp5 : 5 ≤ p
  · have hpS : p ∈ S := by
      rw [hSdef, mem_filter, mem_Icc]
      exact ⟨⟨hp5, Nat.le_floor hpz⟩, hp⟩
    exact hasieve p hpS
  · push Not at hp5
    interval_cases p
    · norm_num at hp
    · norm_num at hp
    · intro h; omega
    · intro h; omega
    · norm_num at hp

#print axioms lema_B_fraco

end LemaBFraco
