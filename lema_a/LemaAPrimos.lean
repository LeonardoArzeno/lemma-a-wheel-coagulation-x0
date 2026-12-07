/-
# Lema A, módulo 5: estimativas de primos e a escolha de Q (07/12/2026)

Entradas do Mathlib: `Chebyshev.theta_le_log4_mul_x` (θ x ≤ x log 4) e `Chebyshev.theta_ge`
(θ n ≥ n log 2 − log (n + 1) − 2 √n log n), séries harmônicas.

Provado neste arquivo:
- `bloco_sup`: `∑_{4^j < p ≤ 4^{j+1}} 1/p ≤ 4/j` (`j ≥ 1`).
- `bloco_inf`: `∑_{4^j < p ≤ 4^{j+1}} 1/p ≥ 1/(4 (j+1) log 4)` (`j ≥ 11`).
- `prod_primos_le_meio`: `∏_{4^{4t} < p ≤ 4^{128t}} (1 − 2/p) ≤ 1/2` (`t ≥ 3`).
- `guloso`: dentro de um conjunto com produto `≤ 1/2`, há um subconjunto com produto em
  `[1/2 − 1/A, 1/2]`.
- `soma_inv_primos_le`: `∑_{p ≤ 4^N} 1/p ≤ 6 + 4 log N`.
- `Bfat_le`: `Bfat Ps ≤ 35 exp (23 ∑_{p ∈ Ps} 1/p)`.
-/
import LemaAVariancia

open Finset Real

namespace LemaA

/-- Os primos em `(a, b]`. -/
def primosIoc (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

theorem theta_nat (n : ℕ) : Chebyshev.theta n = ∑ p ∈ primosIoc 0 n, Real.log p := by
  unfold Chebyshev.theta primosIoc
  rw [Nat.floor_natCast]

theorem soma_primosIoc_consec (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ p ∈ primosIoc a b, f p + ∑ p ∈ primosIoc b c, f p = ∑ p ∈ primosIoc a c, f p := by
  unfold primosIoc
  rw [sum_filter, sum_filter, sum_filter, sum_Ioc_consecutive _ hab hbc]

theorem mem_primosIoc {a b p : ℕ} : p ∈ primosIoc a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  unfold primosIoc
  rw [mem_filter, mem_Ioc, and_assoc]

theorem soma_blocos_primos (f : ℕ → ℝ) (a n : ℕ) :
    ∑ p ∈ primosIoc (4 ^ a) (4 ^ (a + n)), f p =
      ∑ j ∈ range n, ∑ p ∈ primosIoc (4 ^ (a + j)) (4 ^ (a + j + 1)), f p := by
  induction n with
  | zero => simp [primosIoc]
  | succ n ih =>
    rw [show a + (n + 1) = a + n + 1 by ring, sum_range_succ, ← ih, soma_primosIoc_consec _
      (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right (by norm_num) (by omega))]

theorem log_quatro : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem bloco_sup (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), (1 / (p : ℝ)) ≤ 4 / j := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hterm : ∀ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)),
      1 / (p : ℝ) ≤ Real.log p / ((4 : ℝ) ^ j * (j * Real.log 4)) := by
    intro p hp
    rw [mem_primosIoc] at hp
    have hp1 : (4 : ℝ) ^ j < p := by exact_mod_cast hp.1
    have hlogp : (j : ℝ) * Real.log 4 ≤ Real.log p := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpos hp1.le
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : (4 : ℝ) ^ j * (j * Real.log 4) ≤ p * Real.log p :=
      mul_le_mul hp1.le hlogp (by positivity) (by linarith)
    linarith
  have hsoma : ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), Real.log p ≤
      Real.log 4 * (4 : ℝ) ^ (j + 1) := by
    have h1 := soma_primosIoc_consec (fun p => Real.log p) (Nat.zero_le (4 ^ j))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have h0 : 0 ≤ ∑ p ∈ primosIoc 0 (4 ^ j), Real.log p :=
      sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    have h2 := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ (j + 1) : ℕ) : ℝ)) (by positivity)
    rw [theta_nat] at h2
    push_cast at h2
    linarith
  calc ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), (1 / (p : ℝ))
      ≤ ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), Real.log p / ((4 : ℝ) ^ j * (j * Real.log 4)) :=
        sum_le_sum hterm
    _ = (∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), Real.log p) /
          ((4 : ℝ) ^ j * (j * Real.log 4)) := by rw [sum_div]
    _ ≤ (Real.log 4 * (4 : ℝ) ^ (j + 1)) / ((4 : ℝ) ^ j * (j * Real.log 4)) := by
        gcongr
    _ = 4 / j := by
        rw [pow_succ]
        field_simp

theorem pot_dois_ge (j : ℕ) (hj : 11 ≤ j) : 20 * (j + 1) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem bloco_inf (j : ℕ) (hj : 11 ≤ j) :
    1 / (4 * ((j : ℝ) + 1) * Real.log 4) ≤
      ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), (1 / (p : ℝ)) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog4 := log_quatro
  have hL0 : 0 < Real.log 2 := by linarith
  set a : ℝ := (2 : ℝ) ^ j with ha
  have h2j : (20 : ℝ) * (j + 1) ≤ a := by
    rw [ha]; exact_mod_cast pot_dois_ge j hj
  have hj1 : (12 : ℝ) ≤ j + 1 := by
    have : (11 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have ha20 : (240 : ℝ) ≤ a := by linarith
  have h4j : (4 : ℝ) ^ j = a ^ 2 := by rw [ha, ← pow_mul, mul_comm, pow_mul]; norm_num
  set X := ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), Real.log p with hXdef
  -- X ≥ 4^j
  have hX : a ^ 2 ≤ X := by
    have h1 := soma_primosIoc_consec (fun p => Real.log p) (Nat.zero_le (4 ^ j))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hge := Chebyshev.theta_ge (4 ^ (j + 1))
    have hle := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ j : ℕ) : ℝ)) (by positivity)
    rw [theta_nat] at hge hle
    push_cast at hge hle
    have hsqrt : Real.sqrt ((4 : ℝ) ^ (j + 1)) = 2 * a := by
      rw [show (4 : ℝ) ^ (j + 1) = (2 * a) ^ 2 by rw [pow_succ, h4j]; ring]
      exact Real.sqrt_sq (by positivity)
    have hlogpow : Real.log ((4 : ℝ) ^ (j + 1)) = (j + 1) * Real.log 4 := by
      rw [Real.log_pow]; push_cast; ring
    have hlog1 : Real.log ((4 : ℝ) ^ (j + 1) + 1) ≤ (j + 2) * Real.log 4 := by
      calc Real.log ((4 : ℝ) ^ (j + 1) + 1) ≤ Real.log ((4 : ℝ) ^ (j + 2)) := by
            apply Real.log_le_log (by positivity)
            rw [show (4 : ℝ) ^ (j + 2) = 4 * 4 ^ (j + 1) by ring]
            have : (1 : ℝ) ≤ 4 ^ (j + 1) := one_le_pow₀ (by norm_num)
            linarith
        _ = (j + 2) * Real.log 4 := by rw [Real.log_pow]; push_cast; ring
    rw [hsqrt, hlogpow] at hge
    have h4j1 : (4 : ℝ) ^ (j + 1) = 4 * a ^ 2 := by rw [pow_succ, h4j]; ring
    rw [h4j1] at hge hlog1
    rw [h4j] at hle
    -- θ(4^{j+1}) = θ(4^j) + X
    have hθ : ∑ p ∈ primosIoc 0 (4 ^ (j + 1)), Real.log p =
        ∑ p ∈ primosIoc 0 (4 ^ j), Real.log p + X := h1.symm
    -- X ≥ 4 a² log 2 − (j+2) log 4 − 2(2a)(j+1) log 4 − a² log 4
    have hXlow : 2 * Real.log 2 * (a ^ 2 - (j + 2) - 4 * a * (j + 1)) ≤ X := by
      rw [hlog4] at hge hlog1 hle
      nlinarith
    have hb1 : 4 * a * (j + 1) ≤ a ^ 2 / 5 := by nlinarith
    have hb2 : ((j : ℝ) + 2) ≤ a ^ 2 / 200 := by nlinarith
    have hbr : 0.795 * a ^ 2 ≤ a ^ 2 - (j + 2) - 4 * a * (j + 1) := by linarith
    have hfim : a ^ 2 ≤ 2 * Real.log 2 * (0.795 * a ^ 2) := by nlinarith
    calc a ^ 2 ≤ 2 * Real.log 2 * (0.795 * a ^ 2) := hfim
      _ ≤ 2 * Real.log 2 * (a ^ 2 - (j + 2) - 4 * a * (j + 1)) := by gcongr
      _ ≤ X := hXlow
  have hterm : ∀ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)),
      Real.log p / ((4 : ℝ) ^ (j + 1) * ((j + 1) * Real.log 4)) ≤ 1 / (p : ℝ) := by
    intro p hp
    rw [mem_primosIoc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.2.pos
    have hp2 : (p : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast hp.2.1
    have hlogp : Real.log p ≤ ((j : ℝ) + 1) * Real.log 4 := by
      rw [show ((j : ℝ) + 1) * Real.log 4 = Real.log ((4 : ℝ) ^ (j + 1)) by
        rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log hp0 hp2
    rw [div_le_div_iff₀ (by positivity) hp0]
    have : Real.log p * p ≤ ((j : ℝ) + 1) * Real.log 4 * (4 : ℝ) ^ (j + 1) :=
      mul_le_mul hlogp hp2 hp0.le (by positivity)
    nlinarith [Real.log_natCast_nonneg p]
  calc 1 / (4 * ((j : ℝ) + 1) * Real.log 4)
      = (4 : ℝ) ^ j / ((4 : ℝ) ^ (j + 1) * ((j + 1) * Real.log 4)) := by
        rw [pow_succ]
        field_simp
    _ ≤ X / ((4 : ℝ) ^ (j + 1) * ((j + 1) * Real.log 4)) := by
        rw [h4j]; gcongr
    _ = ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)),
          Real.log p / ((4 : ℝ) ^ (j + 1) * ((j + 1) * Real.log 4)) := by rw [hXdef, sum_div]
    _ ≤ ∑ p ∈ primosIoc (4 ^ j) (4 ^ (j + 1)), (1 / (p : ℝ)) := sum_le_sum hterm

theorem harmonic_dif (a m : ℕ) :
    ((harmonic (a + m) : ℚ) : ℝ) - (harmonic a : ℝ) =
      ∑ j ∈ range m, 1 / ((a : ℝ) + j + 1) := by
  unfold harmonic
  rw [sum_range_add]
  push_cast
  rw [add_sub_cancel_left]
  apply sum_congr rfl
  intro j _
  ring

theorem soma_inv_primos_inf (t : ℕ) (ht : 3 ≤ t) :
    (5 * Real.log 2 - 1) / (8 * Real.log 2) ≤
      ∑ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), (1 / (p : ℝ)) := by
  have hl2 := Real.log_two_gt_d9
  have hlog4 := log_quatro
  have hL0 : 0 < Real.log 2 := by linarith
  rw [show 128 * t = 4 * t + 124 * t by ring, soma_blocos_primos]
  have hblocos : ∀ j ∈ range (124 * t), 1 / (4 * Real.log 4) * (1 / ((4 * t : ℕ) + (j : ℝ) + 1)) ≤
      ∑ p ∈ primosIoc (4 ^ (4 * t + j)) (4 ^ (4 * t + j + 1)), (1 / (p : ℝ)) := by
    intro j _
    have := bloco_inf (4 * t + j) (by omega)
    push_cast at this ⊢
    calc 1 / (4 * Real.log 4) * (1 / (4 * (t : ℝ) + j + 1))
        = 1 / (4 * ((4 * (t : ℝ) + j) + 1) * Real.log 4) := by
          field_simp
      _ ≤ _ := this
  have hH : Real.log 32 - 1 ≤ ((harmonic (4 * t + 124 * t) : ℚ) : ℝ) - (harmonic (4 * t) : ℝ) := by
    have h1 := log_add_one_le_harmonic (4 * t + 124 * t)
    have h2 := harmonic_le_one_add_log (4 * t)
    have ht' : (0 : ℝ) < 4 * t := by positivity
    have h3 : Real.log 32 + Real.log ((4 * t : ℕ) : ℝ) ≤ Real.log (((4 * t + 124 * t + 1 : ℕ)) : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    linarith
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  calc (5 * Real.log 2 - 1) / (8 * Real.log 2)
      = 1 / (4 * Real.log 4) * (Real.log 32 - 1) := by
        rw [hlog32, hlog4]; field_simp; ring
    _ ≤ 1 / (4 * Real.log 4) * (((harmonic (4 * t + 124 * t) : ℚ) : ℝ) - (harmonic (4 * t) : ℝ)) := by
        gcongr
    _ = ∑ j ∈ range (124 * t), 1 / (4 * Real.log 4) * (1 / ((4 * t : ℕ) + (j : ℝ) + 1)) := by
        rw [harmonic_dif, mul_sum]
    _ ≤ _ := sum_le_sum hblocos

theorem prod_primos_le_meio (t : ℕ) (ht : 3 ≤ t) :
    ∏ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), (1 - 2 / (p : ℝ)) ≤ 1 / 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hS := soma_inv_primos_inf t ht
  have hfac : ∀ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)),
      1 - 2 / (p : ℝ) ≤ Real.exp (-(2 * (1 / (p : ℝ)))) := by
    intro p _
    have := Real.add_one_le_exp (-(2 * (1 / (p : ℝ))))
    linarith [show 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
  have hfac0 : ∀ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), 0 ≤ 1 - 2 / (p : ℝ) := by
    intro p hp
    rw [mem_primosIoc] at hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.2.two_le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  calc ∏ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), (1 - 2 / (p : ℝ))
      ≤ ∏ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), Real.exp (-(2 * (1 / (p : ℝ)))) :=
        prod_le_prod hfac0 hfac
    _ = Real.exp (-(2 * ∑ p ∈ primosIoc (4 ^ (4 * t)) (4 ^ (128 * t)), (1 / (p : ℝ)))) := by
        rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
    _ ≤ Real.exp (-(Real.log 2)) := by
        apply Real.exp_le_exp.2
        have hL0 : 0 < Real.log 2 := by linarith
        have : Real.log 2 ≤ 2 * ((5 * Real.log 2 - 1) / (8 * Real.log 2)) := by
          rw [show 2 * ((5 * Real.log 2 - 1) / (8 * Real.log 2)) =
              (5 * Real.log 2 - 1) / (4 * Real.log 2) by field_simp; ring,
            le_div_iff₀ (by positivity)]
          nlinarith
        linarith
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Escolha gulosa de um subconjunto com produto em `[1/2 − 1/A, 1/2]`. -/
theorem guloso (A : ℕ) (hA : 2 ≤ A) (s : Finset ℕ) (hs : ∀ q ∈ s, A < q)
    (hprod : ∏ q ∈ s, (1 - 2 / (q : ℝ)) ≤ 1 / 2) :
    ∃ t ⊆ s, 1 / 2 - 1 / (A : ℝ) ≤ ∏ q ∈ t, (1 - 2 / (q : ℝ)) ∧
      ∏ q ∈ t, (1 - 2 / (q : ℝ)) ≤ 1 / 2 := by
  induction s using Finset.induction_on with
  | empty => norm_num at hprod
  | insert a s ha ih =>
    by_cases h : ∏ q ∈ s, (1 - 2 / (q : ℝ)) ≤ 1 / 2
    · obtain ⟨t, hts, ht⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq)) h
      exact ⟨t, hts.trans (subset_insert a s), ht⟩
    · have h' : 1 / 2 < ∏ q ∈ s, (1 - 2 / (q : ℝ)) := not_le.1 h
      refine ⟨insert a s, subset_refl _, ?_, hprod⟩
      rw [prod_insert ha]
      have haA : (A : ℝ) < a := by exact_mod_cast hs a (mem_insert_self a s)
      have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
      have hA0 : (0 : ℝ) < A := by linarith
      have hfac : 1 - 2 / (A : ℝ) ≤ 1 - 2 / (a : ℝ) := by
        have : 2 / (a : ℝ) ≤ 2 / (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) hA0 haA.le
        linarith
      have hfac0 : 0 ≤ 1 - 2 / (A : ℝ) := by
        rw [sub_nonneg, div_le_one hA0]; exact_mod_cast hA
      calc 1 / 2 - 1 / (A : ℝ) = (1 - 2 / (A : ℝ)) * (1 / 2) := by ring
        _ ≤ (1 - 2 / (a : ℝ)) * ∏ q ∈ s, (1 - 2 / (q : ℝ)) :=
            mul_le_mul hfac h'.le (by norm_num) (by linarith)

theorem soma_inv_primos_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ primosIoc 0 (4 ^ N), (1 / (p : ℝ)) ≤ 6 + 4 * Real.log N := by
  have hsplit := soma_primosIoc_consec (fun p => 1 / (p : ℝ)) (Nat.zero_le (4 ^ 1))
    (Nat.pow_le_pow_right (by norm_num) hN)
  rw [← hsplit]
  have h1 : ∑ p ∈ primosIoc 0 (4 ^ 1), (1 / (p : ℝ)) ≤ 2 := by
    calc ∑ p ∈ primosIoc 0 (4 ^ 1), (1 / (p : ℝ)) ≤ ∑ _p ∈ primosIoc 0 (4 ^ 1), (1 / 2 : ℝ) := by
          apply sum_le_sum
          intro p hp
          rw [mem_primosIoc] at hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.2.two_le
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
      _ ≤ 2 := by
          rw [sum_const, nsmul_eq_mul]
          have : (primosIoc 0 (4 ^ 1)).card ≤ 4 := by
            unfold primosIoc
            exact (card_filter_le _ _).trans (by simp)
          have h4 : ((primosIoc 0 (4 ^ 1)).card : ℝ) ≤ 4 := by exact_mod_cast this
          calc ((primosIoc 0 (4 ^ 1)).card : ℝ) * (1 / 2) ≤ 4 * (1 / 2) := by gcongr
            _ = 2 := by norm_num
  have h2 : ∑ p ∈ primosIoc (4 ^ 1) (4 ^ N), (1 / (p : ℝ)) ≤ 4 + 4 * Real.log N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = 1 + m := ⟨N - 1, by omega⟩
    rw [soma_blocos_primos]
    calc ∑ j ∈ range m, ∑ p ∈ primosIoc (4 ^ (1 + j)) (4 ^ (1 + j + 1)), (1 / (p : ℝ))
        ≤ ∑ j ∈ range m, (4 / ((1 + j : ℕ) : ℝ)) :=
          sum_le_sum (fun j _ => bloco_sup (1 + j) (by omega))
      _ = 4 * ((harmonic m : ℚ) : ℝ) := by
          unfold harmonic
          push_cast
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
      _ ≤ 4 * (1 + Real.log m) := by
          have := harmonic_le_one_add_log m
          linarith
      _ ≤ 4 + 4 * Real.log ((1 + m : ℕ) : ℝ) := by
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm; simp
          · have : Real.log m ≤ Real.log ((1 + m : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast hm) (by push_cast; linarith)
            linarith
  linarith

theorem Bfat_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) :
    Bfat Ps ≤ 35 * Real.exp (23 * ∑ p ∈ Ps, (1 / (p : ℝ))) := by
  unfold Bfat
  rw [← prod_filter_mul_prod_filter_not Ps (fun p => p < 5)]
  have h1 : ∏ p ∈ Ps.filter (fun p => p < 5), (1 + σp p) ≤ 35 := by
    calc ∏ p ∈ Ps.filter (fun p => p < 5), (1 + σp p)
        ≤ ∏ p ∈ Ps.filter (fun p => p < 5), (1 + 2 * (p : ℝ)) := by
          apply prod_le_prod (fun p _ => by linarith [σp_nonneg p])
          intro p hp
          rw [mem_filter] at hp
          haveI : NeZero p := ⟨(hPs p hp.1).ne_zero⟩
          linarith [σp_le_dois p]
      _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), (1 + 2 * (p : ℝ)) := by
          apply prod_le_prod_of_subset_of_one_le
          · intro p hp
            rw [mem_filter] at hp
            have hpp := hPs p hp.1
            have h2 := hpp.two_le
            have h5 : p < 5 := hp.2
            interval_cases p
            · simp
            · simp
            · exact absurd hpp (by norm_num)
          · intro p _
            have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
            linarith
          · intro p _ _
            have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
            linarith
      _ = 35 := by norm_num
  have h2 : ∏ p ∈ Ps.filter (fun p => ¬ p < 5), (1 + σp p) ≤
      Real.exp (23 * ∑ p ∈ Ps, (1 / (p : ℝ))) := by
    calc ∏ p ∈ Ps.filter (fun p => ¬ p < 5), (1 + σp p)
        ≤ ∏ p ∈ Ps.filter (fun p => ¬ p < 5), Real.exp (23 * (1 / (p : ℝ))) := by
          apply prod_le_prod (fun p _ => by linarith [σp_nonneg p])
          intro p hp
          rw [mem_filter] at hp
          haveI : Fact p.Prime := ⟨hPs p hp.1⟩
          have h5 : 5 ≤ p := by omega
          have hσ := σp_le_primo (p := p) h5
          have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
          have hb : 8 * (p : ℝ) / ((p : ℝ) - 2) ^ 2 ≤ 23 * (1 / (p : ℝ)) := by
            rw [div_le_iff₀ (by nlinarith), mul_one_div, div_mul_eq_mul_div,
              le_div_iff₀ (by linarith)]
            nlinarith
          have := Real.add_one_le_exp (23 * (1 / (p : ℝ)))
          linarith
      _ = Real.exp (23 * ∑ p ∈ Ps.filter (fun p => ¬ p < 5), (1 / (p : ℝ))) := by
          rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp (23 * ∑ p ∈ Ps, (1 / (p : ℝ))) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p _ _ => by positivity)
  have h1' : 0 ≤ ∏ p ∈ Ps.filter (fun p => ¬ p < 5), (1 + σp p) :=
    prod_nonneg (fun p _ => by linarith [σp_nonneg p])
  calc (∏ p ∈ Ps.filter (fun p => p < 5), (1 + σp p)) *
        ∏ p ∈ Ps.filter (fun p => ¬ p < 5), (1 + σp p)
      ≤ 35 * ∏ p ∈ Ps.filter (fun p => ¬ p < 5), (1 + σp p) :=
        mul_le_mul_of_nonneg_right h1 h1'
    _ ≤ 35 * Real.exp (23 * ∑ p ∈ Ps, (1 / (p : ℝ))) := by gcongr

end LemaA
