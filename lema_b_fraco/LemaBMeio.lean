/-
# Lema B em z^θ para todo θ < 1/2: crivo linear + Bombieri–Vinogradov (07/12/2026)

O QUE ESTE ARQUIVO PROVA (zero `sorry`; `#print axioms lema_B_meio`: propext, Classical.choice, Quot.sound)
  * `lema_B_meio` : para todo 0 < θ < 1/2 existe z₀ tal que, para todo z ≥ z₀, há n com
        z < n < z²,  6 ∣ n,  n − 1 primo,  e nenhum primo q ≤ z^θ divide n² − 1.
  * `lema_B_meio_estrito` : a mesma coisa na forma "primo p ∈ (z, z²) com p + 2 sem fator primo < z^θ".
  * Peças: `densidade` (g = 1/φ tem dimensão linear de Rosser–Iwaniec, via Mertens com erro 15/log x),
    `soma_d_eq_psi` (a soma do crivo sobre d ∣ n é ψ(x; d, −2)), `numerico`.

COMO
  x = z²/4, conjunto {p + 2 : p ≤ x} com pesos Λ(n − 2), primos crivados 3 ≤ q < z^θ,
  nível D = z^{(1+2θ)/2} ≤ √x/(log x)^B, s = log D / log z^θ = (1+2θ)/(2θ) > 2, f(s) > 0.

FERRAMENTAS EXTERNAS (google-deepmind/formal-papers, rev v4.36.0; nenhuma é axioma)
  * `PaperLib.NumberTheory.Sieve.exists_linearSieve_lower_le_siftedSum_Icc` (Rosser–Iwaniec / Jurkat–Richert)
  * `Nat.linearSievef_pos` (f(s) > 0 para s > 2)
  * `Chebyshev.exists_bombieri_vinogradov_psiIntMod` (Bombieri–Vinogradov, todos os módulos)
  * `EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le` (Mertens)
  * Mathlib: `Chebyshev.psi_sub_theta_le`, `Chebyshev.psi_le_const_mul_self`.

COMO COMPILAR (WSL, ~/gemeos_paperlib): ver compila.sh
-/
import Mathlib
import PaperLib.NumberTheory.Sieve.RosserIwaniec
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.Sieve.LinearSieveFunctions

open Finset Real

namespace LemaBMeio

/-! ## A. A densidade `g(d) = 1/φ(d)` tem dimensão linear de Rosser–Iwaniec -/

/-- Densidade local do crivo sobre `{p + 2}`: `g(d) = 1/φ(d)`. -/
noncomputable def g (d : ℕ) : ℝ := 1 / (d.totient : ℝ)

theorem g_prime {p : ℕ} (hp : p.Prime) : g p = 1 / ((p : ℝ) - 1) := by
  rw [g, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

/-- `(1 − 1/(p−1))⁻¹ ≤ 1 + 1/p + 6/p²` para `p ≥ 3`. -/
theorem cota_local {q : ℝ} (hq : 3 ≤ q) :
    (1 - 1 / (q - 1))⁻¹ ≤ 1 + 1 / q + 6 / q ^ 2 := by
  have hq1 : 0 < q - 1 := by linarith
  have hpos : 0 < 1 - 1 / (q - 1) := by
    rw [sub_pos, div_lt_one hq1]; linarith
  have key : 1 ≤ (1 - 1 / (q - 1)) * (1 + 1 / q + 6 / q ^ 2) := by
    have e : (1 - 1 / (q - 1)) * (1 + 1 / q + 6 / q ^ 2) =
        1 + (4 * q - 12) / (q ^ 2 * (q - 1)) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (4 * q - 12) / (q ^ 2 * (q - 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  calc (1 - 1 / (q - 1))⁻¹ = (1 - 1 / (q - 1))⁻¹ * 1 := by ring
    _ ≤ (1 - 1 / (q - 1))⁻¹ * ((1 - 1 / (q - 1)) * (1 + 1 / q + 6 / q ^ 2)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hpos.le)
    _ = 1 + 1 / q + 6 / q ^ 2 := by rw [inv_mul_cancel_left₀ hpos.ne']

/-- `exp t ≤ 1 + t · exp T` para `0 ≤ t ≤ T`. -/
theorem exp_le_one_add {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t ≤ 1 + t * Real.exp T := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have : t * Real.exp t ≤ t * Real.exp T := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htT) ht
  linarith

/-- Soma sobre `insert a s` de termos não negativos. -/
theorem sum_insert_le' (a : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ insert a s, f n ≤ f a + ∑ n ∈ s, f n := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]; linarith [hf a]
  · rw [sum_insert ha]

/-- Soma de `1/p` sobre primos em `[w, z]` (Mertens com erro `O(1/log w)`, PaperLib). -/
theorem soma_inv_primos {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ (Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)), (1 / (p : ℝ))) ≤
      Real.log (Real.log z / Real.log w) + 32 / Real.log w := by
  have hz : 2 ≤ z := hw.trans hwz
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  set Az := (Icc 1 ⌊z⌋₊).filter Nat.Prime
  set Aw := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hsub : (Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)) ⊆
      insert ⌊w⌋₊ (Az \ Aw) := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    rw [mem_insert, mem_sdiff]
    by_cases hpw : p = ⌊w⌋₊
    · left; exact hpw
    · right
      refine ⟨mem_filter.2 ⟨mem_Icc.2 hp.1, hp.2.1⟩, ?_⟩
      intro hAw
      simp only [Aw, mem_filter, mem_Icc] at hAw
      have h1 : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hAw.1.2) (Nat.floor_le (by linarith))
      have h2 : p ≤ ⌊w⌋₊ := hAw.1.2
      have h3 : ⌊w⌋₊ ≤ p := Nat.floor_le_of_le hp.2.2
      exact hpw (le_antisymm h2 h3)
  have hAwAz : Aw ⊆ Az := by
    intro p hp
    simp only [Aw, Az, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_le_floor hwz)⟩, hp.2⟩
  have hsum_sdiff : (∑ p ∈ Az \ Aw, (1 / (p : ℝ))) =
      (∑ p ∈ Az, (1 / (p : ℝ))) - ∑ p ∈ Aw, (1 / (p : ℝ)) := by
    rw [sum_sdiff_eq_sub hAwAz]
  have hMz := abs_le.1 (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hz)
  have hMw := abs_le.1 (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hw)
  have hfloor : (1 : ℝ) / (⌊w⌋₊ : ℝ) ≤ 2 / Real.log w := by
    have hf1 : w / 2 ≤ (⌊w⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one w; linarith
    have hlogw : Real.log w ≤ w := by
      have := Real.log_le_sub_one_of_pos (show 0 < w by linarith); linarith
    rw [div_le_div_iff₀ (by linarith) hlw]
    linarith
  have h15 : 15 / Real.log z ≤ 15 / Real.log w :=
    div_le_div_of_nonneg_left (by norm_num) hlw (Real.log_le_log (by linarith) hwz)
  have hlogdiv : Real.log (Real.log z / Real.log w) =
      Real.log (Real.log z) - Real.log (Real.log w) := Real.log_div hlz.ne' hlw.ne'
  calc (∑ p ∈ (Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)), (1 / (p : ℝ)))
      ≤ ∑ p ∈ insert ⌊w⌋₊ (Az \ Aw), (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (⌊w⌋₊ : ℝ) + ∑ p ∈ Az \ Aw, (1 / (p : ℝ)) :=
        sum_insert_le' _ _ (fun p => 1 / (p : ℝ)) (fun _ => by positivity)
    _ ≤ Real.log (Real.log z / Real.log w) + 32 / Real.log w := by
        rw [hsum_sdiff, hlogdiv]
        have e : (32 : ℝ) / Real.log w = 2 / Real.log w + 15 / Real.log w + 15 / Real.log w := by
          ring
        rw [e]
        linarith

/-- `∑_{p ∈ F} 1/p² ≤ 2/⌈w⌉` para primos `p ≥ w`. -/
theorem soma_inv_quadrados {w : ℝ} (hw : 2 ≤ w) (F : Finset ℕ)
    (hF : ∀ p ∈ F, w ≤ (p : ℝ)) :
    (∑ p ∈ F, (1 / (p : ℝ) ^ 2)) ≤ 2 / Real.log w := by
  set k : ℕ := ⌈w⌉₊ - 1
  set M : ℕ := F.sup id + 1
  have hceil : 2 ≤ ⌈w⌉₊ := by
    have : (2 : ℝ) ≤ ⌈w⌉₊ := le_trans hw (Nat.le_ceil w)
    exact_mod_cast this
  have hsub : F ⊆ Ioo k M := by
    intro p hp
    rw [mem_Ioo]
    constructor
    · have : ⌈w⌉₊ ≤ p := Nat.ceil_le.2 (hF p hp)
      omega
    · have : p ≤ F.sup id := le_sup (f := id) hp
      omega
  have h1 : (∑ p ∈ F, (1 / (p : ℝ) ^ 2)) ≤ ∑ i ∈ Ioo k M, ((i : ℝ) ^ 2)⁻¹ := by
    calc (∑ p ∈ F, (1 / (p : ℝ) ^ 2)) = ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ := by
          simp [one_div]
      _ ≤ ∑ i ∈ Ioo k M, ((i : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := sum_Ioo_inv_sq_le (α := ℝ) k M
  have hk : ((k : ℝ) + 1) = (⌈w⌉₊ : ℝ) := by
    have : k + 1 = ⌈w⌉₊ := by omega
    exact_mod_cast this
  rw [hk] at h2
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogw : Real.log w ≤ (⌈w⌉₊ : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
    linarith [Nat.le_ceil w]
  calc _ ≤ 2 / (⌈w⌉₊ : ℝ) := h1.trans h2
    _ ≤ 2 / Real.log w := div_le_div_of_nonneg_left (by norm_num) hlw hlogw

/-- Constante de Rosser–Iwaniec para `g = 1/φ` em primos ímpares. -/
noncomputable def L0 : ℝ := 44 * Real.exp (44 / Real.log 2)

theorem one_le_L0 : 1 ≤ L0 := by
  unfold L0
  have : 1 ≤ Real.exp (44 / Real.log 2) := Real.one_le_exp (by positivity)
  nlinarith

/-- **Dimensão linear de Rosser–Iwaniec** para `g = 1/φ` sobre o produto de primos ímpares. -/
theorem densidade (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Nat.IsRosserIwaniecDensity (∏ p ∈ S, p) g L0 := by
  have hPF : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
  refine ⟨one_le_L0, ?_, ?_, ?_⟩
  · refine ⟨by simp [g], fun a b _ _ hab => ?_⟩
    simp only [g, Nat.totient_mul hab]
    push_cast
    rw [one_div_mul_one_div]
  · intro p hp
    rw [hPF] at hp
    obtain ⟨hpr, hp3⟩ := hS p hp
    rw [g_prime hpr]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    refine ⟨div_nonneg (by norm_num) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  · intro w z hw hwz
    rw [hPF]
    set F := S.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) with hFdef
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    -- passo 1: produto ≤ exp(∑ 1/p + 6 ∑ 1/p²)
    have hprod : (∏ p ∈ F, (1 - g p)⁻¹) ≤
        Real.exp (∑ p ∈ F, (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) := by
      rw [Real.exp_sum]
      apply prod_le_prod₀
      · intro p hp
        obtain ⟨hpr, hp3⟩ := hS p (mem_filter.1 hp).1
        rw [g_prime hpr]
        have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        apply inv_nonneg.2
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · intro p hp
        obtain ⟨hpr, hp3⟩ := hS p (mem_filter.1 hp).1
        rw [g_prime hpr]
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        have := cota_local h3
        have := Real.add_one_le_exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)
        linarith
    -- passo 2: as somas
    have hF1 : (∑ p ∈ F, (1 / (p : ℝ))) ≤
        Real.log (Real.log z / Real.log w) + 32 / Real.log w := by
      have hsub : F ⊆ (Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)) := by
        intro p hp
        rw [hFdef, mem_filter] at hp
        obtain ⟨hpr, _⟩ := hS p hp.1
        rw [mem_filter, mem_Icc]
        exact ⟨⟨hpr.one_le, Nat.le_floor hp.2.2.le⟩, hpr, hp.2.1⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (soma_inv_primos hw hwz)
    have hF2 : (∑ p ∈ F, (1 / (p : ℝ) ^ 2)) ≤ 2 / Real.log w :=
      soma_inv_quadrados hw F (fun p hp => ((mem_filter.1 hp).2.1))
    have hsplit : (∑ p ∈ F, (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) =
        (∑ p ∈ F, (1 / (p : ℝ))) + 6 * ∑ p ∈ F, (1 / (p : ℝ) ^ 2) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl; intro p _; ring
    have htot : (∑ p ∈ F, (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) ≤
        Real.log (Real.log z / Real.log w) + 44 / Real.log w := by
      rw [hsplit]
      have e : (44 : ℝ) / Real.log w = 32 / Real.log w + 6 * (2 / Real.log w) := by ring
      rw [e]
      linarith
    -- passo 3: exponenciar
    have hratio : 0 < Real.log z / Real.log w := div_pos hlz hlw
    have hT : 44 / Real.log w ≤ 44 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) hw)
    have hexp : Real.exp (44 / Real.log w) ≤ 1 + L0 / Real.log w := by
      have := exp_le_one_add (show 0 ≤ 44 / Real.log w by positivity) hT
      have e : 44 / Real.log w * Real.exp (44 / Real.log 2) = L0 / Real.log w := by
        unfold L0; ring
      linarith
    calc (∏ p ∈ F, (1 - g p)⁻¹)
        ≤ Real.exp (∑ p ∈ F, (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) := hprod
      _ ≤ Real.exp (Real.log (Real.log z / Real.log w) + 44 / Real.log w) :=
          Real.exp_le_exp.2 htot
      _ = (Real.log z / Real.log w) * Real.exp (44 / Real.log w) := by
          rw [Real.exp_add, Real.exp_log hratio]
      _ ≤ (Real.log z / Real.log w) * (1 + L0 / Real.log w) :=
          mul_le_mul_of_nonneg_left hexp hratio.le

/-! ## B. Reindexação `n = m + 2` e o resto pelo Bombieri–Vinogradov -/

open ArithmeticFunction in
/-- `∑_{3 ≤ n ≤ K+2} F(n − 2) = ∑_{0 < m ≤ K} F(m)`. -/
theorem reindexa (K : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Icc 3 (K + 2), F (n - 2) = ∑ m ∈ Ioc 0 K, F m := by
  apply sum_nbij' (fun n => n - 2) (fun m => m + 2)
  · intro n hn; simp only [mem_Icc, mem_Ioc] at hn ⊢; omega
  · intro m hm; simp only [mem_Icc, mem_Ioc] at hm ⊢; omega
  · intro n hn; simp only [mem_Icc] at hn; omega
  · intro m _; omega
  · intro n _; rfl

theorem cong_iff (d m : ℕ) : ((m : ℤ) ≡ -2 [ZMOD d]) ↔ d ∣ m + 2 := by
  rw [Int.modEq_iff_dvd]
  have : (-2 : ℤ) - m = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [this, dvd_neg, Int.natCast_dvd_natCast]

open ArithmeticFunction in
/-- A soma do crivo sobre `d ∣ n` é `ψ(x; d, −2)`. -/
theorem soma_d_eq_psi (x : ℝ) (d : ℕ) :
    (∑ n ∈ Icc 3 (⌊x⌋₊ + 2) with d ∣ n, vonMangoldt (n - 2)) = Chebyshev.psiIntMod x d (-2) := by
  rw [Chebyshev.psiIntMod_def, sum_filter, sum_filter]
  simp only [cong_iff]
  have h := reindexa ⌊x⌋₊ (fun m => if d ∣ m + 2 then vonMangoldt m else 0)
  rw [← h]
  apply sum_congr rfl
  intro n hn
  rw [mem_Icc] at hn
  have e : n - 2 + 2 = n := by omega
  simp only [e]

/-- A desigualdade numérica final (variáveis reais livres). -/
theorem numerico {z t k C2 x : ℝ} (hz : 0 < z) (ht1 : 1 ≤ t) (hk : 0 < k)
    (htC : 2 * C2 / k ≤ t) (hx : x = z ^ 2 / 4) (ht3 : t ^ 3 ≤ k / 128 * z) :
    7 * z + 2 * z * t < x * k / t - C2 * x / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h2C : 2 * C2 ≤ t * k := (div_le_iff₀ hk).1 htC
  have hkt : C2 / t ^ 2 ≤ k / (2 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h2C ht0.le
    nlinarith
  have hA : x * k / (2 * t) ≤ x * k / t - C2 * x / t ^ 2 := by
    have e1 : x * k / t - C2 * x / t ^ 2 = x * (k / t - C2 / t ^ 2) := by ring
    have e2 : x * k / (2 * t) = x * (k / t - k / (2 * t)) := by field_simp; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hx0
    linarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have h1t : 1 ≤ t ^ 2 := by nlinarith
  have hB : 7 * z + 2 * z * t ≤ 9 * z * t ^ 2 := by
    have a1 : z ≤ z * t ^ 2 := le_mul_of_one_le_right hz.le h1t
    have a2 : z * t ≤ z * t ^ 2 := mul_le_mul_of_nonneg_left htt hz.le
    linarith
  have hC : 9 * z * t ^ 2 < x * k / (2 * t) := by
    rw [lt_div_iff₀ (by positivity), hx]
    have a1 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ 18 * z by linarith)
    have e2 : 9 * z * t ^ 2 * (2 * t) = 18 * z * t ^ 3 := by ring
    have e3 : 18 * z * (k / 128 * z) = (18 / 128) * (k * z ^ 2) := by ring
    have e4 : z ^ 2 / 4 * k = (1 / 4) * (k * z ^ 2) := by ring
    have hpos : 0 < k * z ^ 2 := by positivity
    rw [e2, e4]
    linarith
  linarith

/-! ## C. O teorema: primos `p ∈ (z, z²)` com `p + 2` sem fator primo `< z^θ`, `θ < 1/2` -/

set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
theorem lema_B_meio_estrito (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / 2) :
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) + 2 < z ^ 2 ∧
      ¬ 3 ∣ p + 2 ∧ ∀ q : ℕ, q.Prime → (q : ℝ) < z ^ θ → ¬ q ∣ p + 2 := by
  obtain ⟨C1, hC1, hLB⟩ :=
    PaperLib.NumberTheory.Sieve.exists_linearSieve_lower_le_siftedSum_Icc one_le_L0
  obtain ⟨B, hB, C2, hC2, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod 2 two_pos
  set s : ℝ := (1 + 2 * θ) / (2 * θ) with hs
  have hs2 : 2 < s := by
    rw [hs, lt_div_iff₀ (by positivity)]; linarith
  have hs1 : 1 ≤ s := by linarith
  set f : ℝ := Nat.linearSievef s with hf
  have hf0 : 0 < f := Nat.linearSievef_pos hs2
  set a : ℝ := (1 + 2 * θ) / 2 with ha
  have ha0 : 0 < a := by positivity
  set δ : ℝ := (1 - 2 * θ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have had : a + δ = 1 := by rw [ha, hδ]; ring
  have hθs : θ * s = a := by rw [hs, ha]; field_simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c1 : ℝ := Real.log 2 / (1 + L0 / Real.log 2) with hc1
  have hL0 : 0 < L0 := lt_of_lt_of_le one_pos one_le_L0
  have hc10 : 0 < c1 := by positivity
  set k : ℝ := f * c1 / (2 * θ) with hk
  have hk0 : 0 < k := by positivity
  -- condições para z grande
  have ev1 : ∀ᶠ z : ℝ in Filter.atTop, 16 ≤ z := Filter.eventually_ge_atTop 16
  have ev2 : ∀ᶠ z : ℝ in Filter.atTop, 4 ≤ z ^ θ :=
    (tendsto_rpow_atTop hθ0).eventually_ge_atTop 4
  have ev3 : ∀ᶠ z : ℝ in Filter.atTop,
      C1 * Real.exp (-s) * (a * Real.log z) ^ (-(1 / 6 : ℝ)) ≤ f / 2 := by
    have ht : Filter.Tendsto (fun z : ℝ => (a * Real.log z) ^ (-(1 / 6 : ℝ)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        (Real.tendsto_log_atTop.const_mul_atTop ha0)
    have hε : 0 < f / 2 / (C1 * Real.exp (-s)) := by positivity
    filter_upwards [(ht.eventually (gt_mem_nhds hε))] with z hz
    have hpos : 0 < C1 * Real.exp (-s) := by positivity
    have := (lt_div_iff₀' hpos).1 hz
    linarith
  have ev4 : ∀ᶠ z : ℝ in Filter.atTop,
      Real.log z ^ B ≤ (1 / (2 * 2 ^ B)) * z ^ δ := by
    have hlo := (isLittleO_log_rpow_rpow_atTop B hδ0).bound
      (show (0 : ℝ) < 1 / (2 * 2 ^ B) by positivity)
    filter_upwards [hlo, Filter.eventually_ge_atTop (3 : ℝ)] with z hz hz3
    have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlz B),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) δ)] at hz
    exact hz
  have ev5 : ∀ᶠ z : ℝ in Filter.atTop, Real.log z ^ (3 : ℝ) ≤ (k / 128) * z := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) one_pos).bound
      (show (0 : ℝ) < k / 128 by positivity)
    filter_upwards [hlo, Filter.eventually_ge_atTop (3 : ℝ)] with z hz hz3
    have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlz _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one] at hz
    exact hz
  have ev6 : ∀ᶠ z : ℝ in Filter.atTop, max 1 (2 * C2 / k) ≤ Real.log z :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨z₀, hz₀⟩ := Filter.eventually_atTop.1
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6)))))
  refine ⟨z₀, fun z hz => ?_⟩
  obtain ⟨hz16, hys4, he3, he4, he5, he6⟩ := hz₀ z hz
  have hz0 : 0 < z := by linarith
  set t : ℝ := Real.log z with ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) he6
  have htC : 2 * C2 / k ≤ t := le_trans (le_max_right _ _) he6
  -- parâmetros do crivo
  set x : ℝ := z ^ 2 / 4 with hx
  have hx2 : 2 ≤ x := by rw [hx]; nlinarith
  have hxz : z ≤ x := by rw [hx]; nlinarith
  have hx0 : 0 ≤ x := by linarith
  set K : ℕ := ⌊x⌋₊ with hK
  set ys : ℝ := z ^ θ with hys
  have hys2 : 2 ≤ ys := by linarith
  set D : ℝ := ys ^ s with hD
  have hDa : D = z ^ a := by
    rw [hD, hys, ← Real.rpow_mul hz0.le, hθs]
  set S : Finset ℕ := (range ⌈ys⌉₊).filter (fun p => p.Prime ∧ 3 ≤ p) with hSdef
  have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp => (mem_filter.1 hp).2
  have hSys : ∀ p ∈ S, (p : ℝ) < ys := fun p hp =>
    Nat.lt_ceil.1 (mem_range.1 (mem_filter.1 hp).1)
  set P : ℕ := ∏ p ∈ S, p with hP
  have hPF : P.primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
  have hPsq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq))
    (fun p hp => (hS p hp).1.squarefree)
  have hP0 : P ≠ 0 := hPsq.ne_zero
  have hP2 : ¬ 2 ∣ P := by
    intro h
    have : 2 ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hP0⟩
    rw [hPF] at this
    have := (hS 2 this).2
    omega
  have hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < ys := by
    intro p hp; rw [hPF] at hp; exact hSys p hp
  -- o crivo linear (cota inferior de Rosser–Iwaniec)
  have hLBz := hLB (P := P) (M := 3) (N := K + 2) hPsq (a := fun n => vonMangoldt (n - 2))
    (g := g) (fun n _ => vonMangoldt_nonneg) (X := x) (z := ys) (s := s) (D := D) hx0
    (hP ▸ densidade S hS) hys2 hpz hs1 hD.symm
  set Pi : ℝ := ∏ p ∈ P.primeFactors, (1 - g p) with hPi
  set sifted : ℝ := (Icc 3 (K + 2)).siftedSum (fun n => vonMangoldt (n - 2)) (Nat.gcd · P)
    with hsifted
  clear_value sifted Pi P S
  -- (i) o erro do crivo linear é ≤ f/2
  have herr : C1 * Real.exp (-s) * Real.log D ^ (-(1 / 6 : ℝ)) ≤ f / 2 := by
    have : Real.log D = a * t := by rw [hDa, Real.log_rpow hz0]
    rw [this]; exact he3
  -- (ii) cota inferior para Π
  have hgpos : ∀ p ∈ P.primeFactors, 0 < 1 - g p := by
    intro p hp
    rw [hPF] at hp
    obtain ⟨hpr, hp3⟩ := hS p hp
    rw [g_prime hpr]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hPi0 : 0 < Pi := by rw [hPi]; exact prod_pos hgpos
  have hPilow : c1 / (θ * t) ≤ Pi := by
    have hd := (densidade S hS).2.2.2 (w := 2) (z := ys) le_rfl hys2
    rw [← hP] at hd
    have hfilt : P.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < ys) =
        P.primeFactors := by
      apply filter_true_of_mem
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by
        rw [hPF] at hp; exact_mod_cast (hS p hp).2
      exact ⟨by linarith, hpz p hp⟩
    rw [hfilt, prod_inv_distrib, ← hPi] at hd
    have hlys : Real.log ys = θ * t := by rw [hys, Real.log_rpow hz0]
    rw [hlys] at hd
    have hM : 0 < θ * t / Real.log 2 * (1 + L0 / Real.log 2) := by positivity
    have h1 := (inv_le_comm₀ hPi0 hM).1 hd
    have h2 : (θ * t / Real.log 2 * (1 + L0 / Real.log 2))⁻¹ = c1 / (θ * t) := by
      rw [hc1]; field_simp
    rw [h2] at h1
    exact h1
  -- (iii) o resto pelo Bombieri–Vinogradov
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx2 : Real.log x ≤ 2 * t := by
    have : Real.log x ≤ Real.log (z ^ 2) := Real.log_le_log (by linarith) (by rw [hx]; nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogxz : t ≤ Real.log x := Real.log_le_log hz0 hxz
  have hDQ : D ≤ Real.sqrt x / Real.log x ^ B := by
    have hsq : Real.sqrt x = z / 2 := by
      rw [hx, show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [hsq, le_div_iff₀ (Real.rpow_pos_of_pos hlogx B)]
    have hB1 : Real.log x ^ B ≤ (2 * t) ^ B := Real.rpow_le_rpow hlogx.le hlogx2 hB.le
    have hB2 : (2 * t) ^ B = 2 ^ B * t ^ B := Real.mul_rpow (by norm_num) (by linarith)
    have h2B : 0 < (2 : ℝ) ^ B := by positivity
    have hzb : 2 ^ B * t ^ B ≤ z ^ δ / 2 := by
      have := mul_le_mul_of_nonneg_left he4 h2B.le
      have e : 2 ^ B * (1 / (2 * 2 ^ B) * z ^ δ) = z ^ δ / 2 := by field_simp
      linarith
    have hzad : z ^ a * z ^ δ = z := by rw [← Real.rpow_add hz0, had, Real.rpow_one]
    have hza : 0 ≤ z ^ a := by positivity
    calc D * Real.log x ^ B ≤ z ^ a * (2 ^ B * t ^ B) := by
          rw [hDa]; exact mul_le_mul_of_nonneg_left (hB1.trans hB2.le) hza
      _ ≤ z ^ a * (z ^ δ / 2) := mul_le_mul_of_nonneg_left hzb hza
      _ = (z ^ a * z ^ δ) / 2 := by ring
      _ = z / 2 := by rw [hzad]
  have hR : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Icc 3 (K + 2) with d ∣ n, vonMangoldt (n - 2)) - g d * x| ≤
        C2 * x / Real.log x ^ (2 : ℝ) := by
    have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        |(∑ n ∈ Icc 3 (K + 2) with d ∣ n, vonMangoldt (n - 2)) - g d * x| ≤
          Chebyshev.maxPsiModErrorInterval x d := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hP0)
      have hcop : IsCoprime (-2 : ℤ) (d : ℤ) := by
        have h2d : Nat.Coprime 2 d := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          exact fun h => hP2 (h.trans hd.1.1)
        have := Nat.isCoprime_iff_coprime.2 h2d
        push_cast at this
        exact this.neg_left
      rw [hK, soma_d_eq_psi x d]
      have hgx : g d * x = x / (d.totient : ℝ) := by rw [g]; ring
      rw [hgx]
      exact Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval hx2 le_rfl hd1 hcop
    have hsub : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆ Icc 1 ⌊D⌋₊ := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      rw [mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hP0), Nat.le_floor hd.2.le⟩
    calc _ ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
          Chebyshev.maxPsiModErrorInterval x d := sum_le_sum hterm
      _ ≤ ∑ q ∈ Icc 1 ⌊D⌋₊, Chebyshev.maxPsiModErrorInterval x q :=
          sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Chebyshev.maxPsiModErrorInterval_nonneg _ _)
      _ ≤ C2 * x / Real.log x ^ (2 : ℝ) := hBV x hx2 D hDQ
  -- (iv) cota inferior para a soma peneirada
  have hsiftlow : x * k / t - C2 * x / t ^ 2 ≤ sifted := by
    have hLB2 := hLBz
    generalize hE : C1 * Real.exp (-s) * Real.log D ^ (-(1 / 6 : ℝ)) = E at hLB2 herr
    generalize hRs : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Icc 3 (K + 2) with d ∣ n, vonMangoldt (n - 2)) - g d * x|) = Rs at hLB2 hR
    have h1 : x * (f / 2) * Pi ≤ x * (f - E) * Pi := by
      apply mul_le_mul_of_nonneg_right _ hPi0.le
      apply mul_le_mul_of_nonneg_left _ hx0
      linarith
    have h2 : x * k / t ≤ x * (f / 2) * Pi := by
      have e : x * k / t = x * (f / 2) * (c1 / (θ * t)) := by
        rw [hk]; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left hPilow (by positivity)
    have h3 : C2 * x / Real.log x ^ (2 : ℝ) ≤ C2 * x / t ^ 2 := by
      rw [Real.rpow_two]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by linarith) hlogxz 2
    have hm : x * (f - E) * Pi - Rs ≤ sifted := hLB2
    linarith
  -- (v) se não houvesse primo bom, a soma peneirada seria pequena
  by_contra hnone
  push Not at hnone
  have hbad : sifted ≤ 7 * z + 2 * z * t := by
    have hterm : ∀ n ∈ Icc 3 (K + 2),
        (if Nat.gcd n P = 1 then vonMangoldt (n - 2) else 0) ≤
          (if n - 2 ≤ ⌊z⌋₊ then vonMangoldt (n - 2) else 0) +
            (if ¬ (n - 2).Prime then vonMangoldt (n - 2) else 0) := by
      intro n hn
      rw [mem_Icc] at hn
      have hL : 0 ≤ vonMangoldt (n - 2) := vonMangoldt_nonneg
      by_cases hg : Nat.gcd n P = 1
      · rw [if_pos hg]
        by_cases hsm : n - 2 ≤ ⌊z⌋₊
        · rw [if_pos hsm]; split_ifs <;> linarith
        · by_cases hpr : (n - 2).Prime
          · exfalso
            set p := n - 2 with hpdef
            have hpn : p + 2 = n := by omega
            have hzp : z < p := Nat.lt_of_floor_lt (by omega)
            have hpx : (p : ℝ) ≤ x := by
              have : p ≤ K := by omega
              exact le_trans (by exact_mod_cast this) (Nat.floor_le hx0)
            have hpz2 : (p : ℝ) + 2 < z ^ 2 := by rw [hx] at hpx; nlinarith
            have hq : ∀ q : ℕ, q.Prime → (q : ℝ) < z ^ θ → ¬ q ∣ p + 2 := by
              intro q hq hqz hqd
              by_cases hq2 : q = 2
              · subst hq2
                rcases hpr.eq_two_or_odd with h2 | h2
                · have : (p : ℝ) = 2 := by exact_mod_cast h2
                  linarith
                · omega
              · have hq3 : 3 ≤ q := by
                  have := hq.two_le; omega
                have hqS : q ∈ S := by
                  rw [hSdef, mem_filter, mem_range]
                  exact ⟨Nat.lt_ceil.2 hqz, hq, hq3⟩
                have hqP : q ∣ P := by
                  rw [hP]; exact dvd_prod_of_mem _ hqS
                have : q ∣ Nat.gcd n P := Nat.dvd_gcd (hpn ▸ hqd) hqP
                rw [hg] at this
                exact hq.one_lt.ne' (Nat.dvd_one.1 this)
            have h3 : ¬ 3 ∣ p + 2 := by
              intro h3
              have h3S : 3 ∈ S := by
                rw [hSdef, mem_filter, mem_range]
                refine ⟨Nat.lt_ceil.2 (by push_cast; linarith), Nat.prime_three, le_rfl⟩
              have hqP : 3 ∣ P := by rw [hP]; exact dvd_prod_of_mem _ h3S
              have : 3 ∣ Nat.gcd n P := Nat.dvd_gcd (hpn ▸ h3) hqP
              rw [hg] at this
              omega
            obtain ⟨q, hq1, hq2, hq3⟩ := hnone p hpr hzp hpz2 h3
            exact hq q hq1 hq2 hq3
          · rw [if_neg hsm, if_pos hpr]; linarith
      · rw [if_neg hg]
        have h1 : 0 ≤ (if n - 2 ≤ ⌊z⌋₊ then vonMangoldt (n - 2) else 0) := by
          split_ifs <;> simp [hL]
        have h2 : 0 ≤ (if ¬ (n - 2).Prime then vonMangoldt (n - 2) else 0) := by
          split_ifs <;> simp [hL]
        linarith
    have hsum : sifted ≤ ∑ m ∈ Ioc 0 K, ((if m ≤ ⌊z⌋₊ then vonMangoldt m else 0) +
        (if ¬ m.Prime then vonMangoldt m else 0)) := by
      rw [hsifted, Finset.siftedSum_def, sum_filter]
      calc _ ≤ ∑ n ∈ Icc 3 (K + 2), ((if n - 2 ≤ ⌊z⌋₊ then vonMangoldt (n - 2) else 0) +
            (if ¬ (n - 2).Prime then vonMangoldt (n - 2) else 0)) := sum_le_sum hterm
        _ = _ := reindexa K (fun m => (if m ≤ ⌊z⌋₊ then vonMangoldt m else 0) +
            (if ¬ m.Prime then vonMangoldt m else 0))
    rw [sum_add_distrib] at hsum
    have hpsi_z : ∑ m ∈ Ioc 0 K, (if m ≤ ⌊z⌋₊ then vonMangoldt m else 0) ≤ Chebyshev.psi z := by
      rw [← sum_filter]
      unfold Chebyshev.psi
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rw [mem_filter, mem_Ioc] at hm
        rw [mem_Ioc]; exact ⟨hm.1.1, hm.2⟩
      · intro _ _ _; exact vonMangoldt_nonneg
    have hpsi_t : ∑ m ∈ Ioc 0 K, (if ¬ m.Prime then vonMangoldt m else 0) =
        Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
    have h4 : Chebyshev.psi z ≤ 7 * z := by
      have := Chebyshev.psi_le_const_mul_self hz0.le
      have hl4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      nlinarith
    have h5 : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * z * t := by
      have := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ x by linarith)
      have hsq : Real.sqrt x = z / 2 := by
        rw [hx, show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rw [hsq] at this
      nlinarith
    linarith
  -- (vi) contradição numérica
  have ht3 : t ^ 3 ≤ (k / 128) * z := by
    have := he5
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    exact this
  have hfinal := numerico hz0 ht1 hk0 htC hx ht3
  linarith

open ArithmeticFunction in
/-- **Lema B em `z^θ` para todo `θ < 1/2`.** Para `z` grande há `n` com `z < n < z²`, `6 ∣ n`
e `n² − 1 = (n − 1)(n + 1)` sem fator primo `≤ z^θ`; além disso `n − 1` é primo. -/
theorem lema_B_meio (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / 2) :
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∃ n : ℕ, z < n ∧ (n : ℝ) < z ^ 2 ∧ 6 ∣ n ∧ (n - 1).Prime ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) ≤ z ^ θ → ¬ (q : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
  set θ' : ℝ := (θ + 1 / 2) / 2 with hθ'
  obtain ⟨z₀, hz₀⟩ := lema_B_meio_estrito θ' (by rw [hθ']; linarith) (by rw [hθ']; linarith)
  refine ⟨max z₀ 4, fun z hz => ?_⟩
  have hz2 : 4 ≤ z := le_trans (le_max_right _ _) hz
  obtain ⟨p, hp, hzp, hp2, h3, hq⟩ := hz₀ z (le_trans (le_max_left _ _) hz)
  have hp2' : 2 < p := by
    have : (2 : ℝ) < p := by linarith
    exact_mod_cast this
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    have : (p : ℝ) = 3 := by exact_mod_cast this.symm
    linarith
  have hm3 : p % 3 = 2 := by
    have h1 : p % 3 ≠ 0 := fun h => hp3 (Nat.dvd_of_mod_eq_zero h)
    have h2 : (p + 2) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h6 : 6 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨p + 1, by push_cast; linarith, by push_cast; linarith, h6, by simpa using hp, ?_⟩
  intro q hqp hqz hqd
  have hzθ : z ^ θ ≤ z := by
    calc z ^ θ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = z := Real.rpow_one z
  have hθθ : z ^ θ < z ^ θ' :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by rw [hθ']; linarith)
  have e : ((p + 1 : ℕ) : ℤ) ^ 2 - 1 = ((p * (p + 2) : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.natCast_dvd_natCast] at hqd
  rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hqp hp).1 h
    subst this
    linarith
  · exact hq q hqp (lt_of_le_of_lt hqz hθθ) h

#print axioms lema_B_meio

private lemma pow_le_list_prod {a : ℝ} (ha : 0 ≤ a) :
    ∀ (l : List ℕ), (∀ q ∈ l, a ≤ (q : ℝ)) → a ^ l.length ≤ (l.prod : ℝ)
  | [], _ => by simp
  | q :: qs, h => by
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    have hq : a ≤ (q : ℝ) := h q (by simp)
    have hqs : a ^ qs.length ≤ (qs.prod : ℝ) :=
      pow_le_list_prod ha qs (fun r hr => h r (by simp [hr]))
    exact mul_le_mul hq hqs (pow_nonneg ha _) (Nat.cast_nonneg _)

open ArithmeticFunction in
/-- **Corolário $P_4$ áspero em $(z, z^2)$.** Para todo `θ ∈ (2/5, 1/2)` e `z` grande há primo `p`
com `z < p`, `p + 2 < z²`, `6 ∣ p + 1`, todo fator primo de `p + 2` maior que `z^θ`, e
`Ω(p + 2) ≤ 4` (isto é, `p + 2 = P₄`). -/
theorem lema_B_P4 (θ : ℝ) (hθ0 : 2 / 5 < θ) (hθ : θ < 1 / 2) :
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∃ p : ℕ, z < p ∧ (p + 2 : ℝ) < z ^ 2 ∧
      p.Prime ∧ 6 ∣ p + 1 ∧ (p + 2).primeFactorsList.length ≤ 4 ∧
      ∀ q : ℕ, q.Prime → q ∣ p + 2 → z ^ θ < q := by
  set θ' : ℝ := (θ + 1 / 2) / 2 with hθ'
  obtain ⟨z₀, hz₀⟩ := lema_B_meio_estrito θ' (by rw [hθ']; linarith) (by rw [hθ']; linarith)
  refine ⟨max z₀ 4, fun z hz => ?_⟩
  have hz4 : 4 ≤ z := le_trans (le_max_right _ _) hz
  have hz1 : 1 < z := by linarith
  have hz0' : 0 < z := by linarith
  obtain ⟨p, hp, hzp, hp2, h3, hq⟩ := hz₀ z (le_trans (le_max_left _ _) hz)
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · have : (2 : ℝ) < p := by linarith
      have : 2 < p := by exact_mod_cast this
      omega
    · exact h
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    have : (p : ℝ) = 3 := by exact_mod_cast this.symm
    linarith
  have hm3 : p % 3 = 2 := by
    have h1 : p % 3 ≠ 0 := fun h => hp3 (Nat.dvd_of_mod_eq_zero h)
    have h2 : (p + 2) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h6 : 6 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hθθ : z ^ θ < z ^ θ' :=
    Real.rpow_lt_rpow_of_exponent_lt hz1 (by rw [hθ']; linarith)
  have hqgt : ∀ q : ℕ, q.Prime → q ∣ p + 2 → z ^ θ < q := by
    intro q hqp hqd
    by_contra hle
    push Not at hle
    exact hq q hqp (lt_of_le_of_lt hle hθθ) hqd
  have hlen : (p + 2).primeFactorsList.length ≤ 4 := by
    by_contra hgt
    push Not at hgt
    set l := (p + 2).primeFactorsList
    have h5 : 5 ≤ l.length := hgt
    have hzθ_pos : 0 ≤ z ^ θ := (Real.rpow_pos_of_pos hz0' θ).le
    have hzθ_ge1 : 1 ≤ z ^ θ := Real.one_le_rpow hz1.le (by linarith)
    have hprod_le : (z ^ θ) ^ l.length ≤ (p + 2 : ℝ) := by
      have h1 := pow_le_list_prod hzθ_pos l (fun q hql =>
        (hqgt q (Nat.prime_of_mem_primeFactorsList hql)
          (Nat.dvd_of_mem_primeFactorsList hql)).le)
      have h2 : l.prod = p + 2 := Nat.prod_primeFactorsList (by omega)
      rwa [h2, Nat.cast_add, Nat.cast_ofNat] at h1
    have hpow5 : (z ^ θ) ^ (5 : ℕ) ≤ (z ^ θ) ^ l.length :=
      pow_le_pow_right₀ hzθ_ge1 h5
    have hrpow : z ^ (5 * θ) = (z ^ θ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (z ^ θ) 5, ← Real.rpow_mul hz0'.le, mul_comm]
      norm_num
    have hlt : z ^ (2 : ℝ) < z ^ (5 * θ) :=
      Real.rpow_lt_rpow_of_exponent_lt hz1 (by linarith)
    rw [Real.rpow_two] at hlt
    linarith
  exact ⟨p, hzp, hp2, hp, h6, hlen, hqgt⟩

#print axioms lema_B_P4

end LemaBMeio
