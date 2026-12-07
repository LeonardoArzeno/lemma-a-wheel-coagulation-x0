/-
# Estrutura Exata em x = 0: Contração do Telégrafo, Coagulação de Lacunas e Obstrução L¹ (07/12/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) das identidades exatas em `x = 0`
desenvolvidas para o estudo da fronteira do Lema B:

1. **Contração do telégrafo (`contracao_telegrafo`, `contracao_telegrafo_abs`):**
   Identidade exata `E[χ ε] = (1 − 2ρ) E[ε] + Cov(χ, ε)` e piso de covariância sob
   contradição `|E[χ ε]| = 1`.
2. **Isolamento aritmético dos abates (`coprimo6_iff_dvd6`, `abates_isolados_mod6`):**
   Para `q ≥ 5` primo e `n₁ < n₂` múltiplos de 6 com `q ∣ n₁² − 1` e `q ∣ n₂² − 1`,
   vale `n₂ − n₁ ≥ q − 2`.
3. **Energia discreta de coagulação (`energia_fusao_simples`, `energia_fusao_isolada`):**
   Identidade exata `E(g') − E(g) = 2 ∑_{i ∈ K} g_i g_{i+1}` para fusões binárias isoladas.
4. **Piso de Cauchy–Schwarz (`cota_cauchy_schwarz_lacunas`, `nao_gelificacao_implica_sobrevivente`):**
   `(∑ g_i)² ≤ (#lacunas) · E(g)` e `E(g) < L² / 2 ⟹ #lacunas ≥ 2`.
5. **Critério de não-gelificação de Gronwall (`gronwall_energia`, `criterio_nao_gelificacao`):**
   `E_k = E_0 ∏ (1 + η_j) ≤ E_0 exp(∑ η_j)` e suficiência de `∑ η_j < log(L² / (2 E_0))`.
6. **Fatoração BBGKY e identidade de Buchstab (`fatoracao_bbgky`, `buchstab_telescopica`):**
   Decomposição exata `η = (|K|/|S|) · (2 média_K(g_i g_{i+1}) / média_S(g²))` e
   telescopagem `|S_k| + ∑ |K_j| = |S_0|`.
7. **Obstrução L¹ em x = 0 (`soma_hp_zero`, `norma_L1_hp_eq_quatro`):**
   Para o fator local de média zero `h_p` da indicadora em `x = 0` (`p ≥ 5`),
   `∑_{k : ZMod p} h_p(k) = 0` e `∑_{k : ZMod p} |h_p(k)| = 4`.
8. **Conflito de escalas do descascamento CRT em x = 0 (`teto_crt_em_x0`, `conflito_escalas_crt`):**
   Usando `Chebyshev.theta_ge`, `primorial H ≤ z²` impõe `H ≤ 8 log z` (para `H ≥ 160000`),
   incompatível com `H ≥ c (log z)²` para todo `z` suficientemente grande.
-/
import Mathlib

open Finset

namespace CoagulacaoX0

/-! ## 1. Identidade exata de contração do telégrafo em `x = 0` -/

section ContracaoTelegrafo

variable {ι : Type*} [DecidableEq ι]

/-- Média empírica sobre um conjunto finito `I`. -/
noncomputable def media (I : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ I, f i) / (I.card : ℝ)

/-- Covariância empírica sobre um conjunto finito `I`. -/
noncomputable def cov (I : Finset ι) (f g : ι → ℝ) : ℝ :=
  (∑ i ∈ I, (f i - media I f) * (g i - media I g)) / (I.card : ℝ)

omit [DecidableEq ι] in
/-- Identidade algébrica exata: `media(f · g) = media(f) · media(g) + cov(f, g)`. -/
theorem media_mul_eq_mul_add_cov (I : Finset ι) (hI : I.Nonempty) (f g : ι → ℝ) :
    media I (fun i => f i * g i) = media I f * media I g + cov I f g := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_ne_zero
  unfold cov
  unfold media
  have hsum : ∑ i ∈ I, (f i - (∑ j ∈ I, f j) / (I.card : ℝ)) *
      (g i - (∑ j ∈ I, g j) / (I.card : ℝ)) =
      (∑ i ∈ I, f i * g i) - (∑ i ∈ I, f i) * (∑ i ∈ I, g i) / (I.card : ℝ) := by
    have h1 : ∀ i ∈ I, (f i - (∑ j ∈ I, f j) / (I.card : ℝ)) *
        (g i - (∑ j ∈ I, g j) / (I.card : ℝ)) =
        f i * g i - f i * ((∑ j ∈ I, g j) / (I.card : ℝ))
        - ((∑ j ∈ I, f j) / (I.card : ℝ)) * g i
        + ((∑ j ∈ I, f j) / (I.card : ℝ)) * ((∑ j ∈ I, g j) / (I.card : ℝ)) := by
      intro i _; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
    field_simp [hcard]
    ring
  rw [hsum]
  field_simp [hcard]
  ring

/-- Média de um sinal multiplicativo `χ_i = 1 − 2 · 1_A(i)` em termos da densidade `ρ = |A ∩ I| / |I|`. -/
theorem media_sinal_flips (I A : Finset ι) (hI : I.Nonempty) :
    media I (fun i => if i ∈ A then (-1 : ℝ) else 1) =
      1 - 2 * (((I ∩ A).card : ℝ) / (I.card : ℝ)) := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_ne_zero
  unfold media
  have h1 : ∑ i ∈ I, (if i ∈ A then (-1 : ℝ) else 1) =
      (I.card : ℝ) - 2 * ((I ∩ A).card : ℝ) := by
    have hrewrite : ∀ i ∈ I, (if i ∈ A then (-1 : ℝ) else 1) =
        (1 : ℝ) - 2 * (if i ∈ A then (1 : ℝ) else 0) := by
      intro i _; split_ifs <;> ring
    rw [sum_congr rfl hrewrite, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      ← mul_sum, sum_boole]
    have hfilt : (I.filter (fun i => i ∈ A)) = I ∩ A := by
      ext i; simp [mem_inter]
    rw [hfilt]
  rw [h1]
  field_simp [hcard]

/-- **Teorema de Contração do Telégrafo:**
`media(χ · ε) = (1 − 2ρ) · media(ε) + cov(χ, ε)`. -/
theorem contracao_telegrafo (I A : Finset ι) (hI : I.Nonempty) (ε : ι → ℝ) :
    let χ : ι → ℝ := fun i => if i ∈ A then -1 else 1
    let ρ : ℝ := ((I ∩ A).card : ℝ) / (I.card : ℝ)
    media I (fun i => χ i * ε i) = (1 - 2 * ρ) * media I ε + cov I χ ε := by
  intro χ ρ
  rw [media_mul_eq_mul_add_cov I hI χ ε, media_sinal_flips I A hI]

/-- Piso exato de covariância quando `|media(χ · ε)| = 1` e `|media(ε)| ≤ 1`. -/
theorem contracao_telegrafo_abs (I A : Finset ι) (hI : I.Nonempty) (ε : ι → ℝ)
    (hε : |media I ε| ≤ 1)
    (hcheio : |media I (fun i => (if i ∈ A then (-1 : ℝ) else 1) * ε i)| = 1) :
    let χ : ι → ℝ := fun i => if i ∈ A then -1 else 1
    let ρ : ℝ := ((I ∩ A).card : ℝ) / (I.card : ℝ)
    1 - |1 - 2 * ρ| ≤ |cov I χ ε| := by
  intro χ ρ
  have h := contracao_telegrafo I A hI ε
  have htri : |media I (fun i => χ i * ε i)| ≤ |1 - 2 * ρ| * |media I ε| + |cov I χ ε| := by
    calc |media I (fun i => χ i * ε i)|
        = |(1 - 2 * ρ) * media I ε + cov I χ ε| := by rw [h]
      _ ≤ |(1 - 2 * ρ) * media I ε| + |cov I χ ε| := abs_add_le _ _
      _ = |1 - 2 * ρ| * |media I ε| + |cov I χ ε| := by rw [abs_mul]
  have hmul : |1 - 2 * ρ| * |media I ε| ≤ |1 - 2 * ρ| := by
    calc |1 - 2 * ρ| * |media I ε| ≤ |1 - 2 * ρ| * 1 :=
          mul_le_mul_of_nonneg_left hε (abs_nonneg _)
      _ = |1 - 2 * ρ| := mul_one _
  linarith [hcheio, htri, hmul]

end ContracaoTelegrafo

/-! ## 2. Isolamento aritmético dos abates para `q ≥ 5` -/

/-- Para `n ≥ 1`, `n² − 1` é coprimo com `6` se e somente se `6 ∣ n`. -/
theorem coprimo6_iff_dvd6 (n : ℕ) (hn : 1 ≤ n) :
    Nat.Coprime (n ^ 2 - 1) 6 ↔ 6 ∣ n := by
  have hsq : 1 ≤ n ^ 2 := by nlinarith
  constructor
  · intro hcop
    have h2 : ¬ 2 ∣ (n ^ 2 - 1) := by
      intro hd
      have : 2 ∣ Nat.gcd (n ^ 2 - 1) 6 := Nat.dvd_gcd hd (by decide)
      rw [hcop.gcd_eq_one] at this
      omega
    have h3 : ¬ 3 ∣ (n ^ 2 - 1) := by
      intro hd
      have : 3 ∣ Nat.gcd (n ^ 2 - 1) 6 := Nat.dvd_gcd hd (by decide)
      rw [hcop.gcd_eq_one] at this
      omega
    have hmod2 : n % 2 = 0 := by
      by_contra hne
      set m := n / 2
      have hm : n = 2 * m + 1 := by omega
      apply h2
      have hcalc : n ^ 2 - 1 = 2 * (2 * m ^ 2 + 2 * m) := by
        zify [hsq]; rw [hm]; push_cast; ring
      exact ⟨2 * m ^ 2 + 2 * m, hcalc⟩
    have hmod3 : n % 3 = 0 := by
      by_contra hne
      have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      set m := n / 3
      apply h3
      rcases h12 with h1 | h2'
      · have hm : n = 3 * m + 1 := by omega
        have hcalc : n ^ 2 - 1 = 3 * (3 * m ^ 2 + 2 * m) := by
          zify [hsq]; rw [hm]; push_cast; ring
        exact ⟨3 * m ^ 2 + 2 * m, hcalc⟩
      · have hm : n = 3 * m + 2 := by omega
        have hcalc : n ^ 2 - 1 = 3 * (3 * m ^ 2 + 4 * m + 1) := by
          zify [hsq]; rw [hm]; push_cast; ring
        exact ⟨3 * m ^ 2 + 4 * m + 1, hcalc⟩
    omega
  · intro hd6
    obtain ⟨k, rfl⟩ := hd6
    have hk : 1 ≤ k := by omega
    rw [Nat.Coprime]
    have h2 : ¬ 2 ∣ ((6 * k) ^ 2 - 1) := by
      have : ((6 * k) ^ 2 - 1) % 2 = 1 := by
        have hcalc : (6 * k) ^ 2 - 1 = 2 * (18 * k ^ 2 - 1) + 1 := by
          zify [hsq]
          have : (1 : ℤ) ≤ 18 * (k : ℤ) ^ 2 := by nlinarith
          have h1 : 1 ≤ 18 * k ^ 2 := by nlinarith
          zify [h1]; ring
        omega
      omega
    have h3 : ¬ 3 ∣ ((6 * k) ^ 2 - 1) := by
      have : ((6 * k) ^ 2 - 1) % 3 = 2 := by
        have hcalc : (6 * k) ^ 2 - 1 = 3 * (12 * k ^ 2 - 1) + 2 := by
          zify [hsq]
          have h1 : 1 ≤ 12 * k ^ 2 := by nlinarith
          zify [h1]; ring
        omega
      omega
    set g := Nat.gcd ((6 * k) ^ 2 - 1) 6
    have hg6 : g ∣ 6 := Nat.gcd_dvd_right _ _
    have hgL : g ∣ (6 * k) ^ 2 - 1 := Nat.gcd_dvd_left _ _
    have hgle : g ≤ 6 := Nat.le_of_dvd (by decide) hg6
    have hgpos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg6 (by decide)
    interval_cases g
    · rfl
    · exact absurd hgL h2
    · exact absurd hgL h3
    · exfalso; omega
    · exfalso; omega
    · exfalso; exact h2 (dvd_trans (by decide : 2 ∣ 6) hgL)

/-- **Teorema de Isolamento Aritmético dos Abates:**
Se `q ≥ 5` é primo e `1 ≤ n₁ < n₂` são múltiplos de `6` ambos abatidos por `q` (`q ∣ n_i² − 1`),
então `n₂ − n₁ ≥ q − 2`. -/
theorem abates_isolados_mod6 {q n₁ n₂ : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hn1_pos : 1 ≤ n₁) (hn1 : 6 ∣ n₁) (hn2 : 6 ∣ n₂) (hlt : n₁ < n₂)
    (hd1 : q ∣ n₁ ^ 2 - 1) (hd2 : q ∣ n₂ ^ 2 - 1) :
    q - 2 ≤ n₂ - n₁ := by
  have hfact : ∀ n : ℕ, 1 ≤ n → q ∣ n ^ 2 - 1 → q ∣ n - 1 ∨ q ∣ n + 1 := by
    intro n hn hd
    have heq : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [hn, (by nlinarith : 1 ≤ n ^ 2)]
      ring
    rw [heq] at hd
    exact hq.dvd_mul.1 hd
  have h1 := hfact n₁ hn1_pos hd1
  have h2 := hfact n₂ (by omega) hd2
  have hd6 : 6 ∣ n₂ - n₁ := Nat.dvd_sub hn2 hn1
  rcases h1 with h1m | h1p <;> rcases h2 with h2m | h2p
  · -- q ∣ n₁ - 1 e q ∣ n₂ - 1 ⟹ q ∣ n₂ - n₁
    have hd : q ∣ n₂ - n₁ := by
      have : n₂ - n₁ = (n₂ - 1) - (n₁ - 1) := by omega
      rw [this]
      exact Nat.dvd_sub h2m h1m
    have hle : q ≤ n₂ - n₁ := Nat.le_of_dvd (by omega) hd
    omega
  · -- q ∣ n₁ - 1 e q ∣ n₂ + 1 ⟹ q ∣ (n₂ - n₁) + 2
    have hd : q ∣ (n₂ - n₁) + 2 := by
      have : (n₂ - n₁) + 2 = (n₂ + 1) - (n₁ - 1) := by omega
      rw [this]
      exact Nat.dvd_sub h2p h1m
    have hle : q ≤ (n₂ - n₁) + 2 := Nat.le_of_dvd (by omega) hd
    omega
  · -- q ∣ n₁ + 1 e q ∣ n₂ - 1 ⟹ q ∣ (n₂ - n₁) - 2; e n₂ - n₁ ≠ 2 pois 6 ∣ n₂ - n₁
    have hne2 : n₂ - n₁ ≠ 2 := by
      intro h2eq
      rw [h2eq] at hd6
      omega
    have hgt2 : 2 < n₂ - n₁ := by
      have hge6 : 6 ≤ n₂ - n₁ := Nat.le_of_dvd (by omega) hd6
      omega
    have hd : q ∣ (n₂ - n₁) - 2 := by
      have : (n₂ - n₁) - 2 = (n₂ - 1) - (n₁ + 1) := by omega
      rw [this]
      exact Nat.dvd_sub h2m h1p
    have hle : q ≤ (n₂ - n₁) - 2 := Nat.le_of_dvd (by omega) hd
    omega
  · -- q ∣ n₁ + 1 e q ∣ n₂ + 1 ⟹ q ∣ n₂ - n₁
    have hd : q ∣ n₂ - n₁ := by
      have : n₂ - n₁ = (n₂ + 1) - (n₁ + 1) := by omega
      rw [this]
      exact Nat.dvd_sub h2p h1p
    have hle : q ≤ n₂ - n₁ := Nat.le_of_dvd (by omega) hd
    omega

/-! ## 3. Energia discreta de coagulação (Smoluchowski exata) -/

/-- Energia quadrática de uma lista de lacunas: `E(g) = ∑ x²`. -/
def energia (g : List ℝ) : ℝ :=
  (g.map (fun x => x ^ 2)).sum

/-- Soma total de uma lista de lacunas. -/
def somaLacunas (g : List ℝ) : ℝ :=
  g.sum

theorem energia_nonneg (g : List ℝ) : 0 ≤ energia g := by
  induction g with
  | nil => simp [energia]
  | cons a t ih =>
    simp only [energia, List.map_cons, List.sum_cons] at ih ⊢
    linarith [sq_nonneg a]

theorem energia_append (g₁ g₂ : List ℝ) :
    energia (g₁ ++ g₂) = energia g₁ + energia g₂ := by
  simp [energia]

/-- **Identidade exata de fusão binária simples:**
Substituir duas lacunas adjacentes `a, b` por `a + b` preserva a soma total e
aumenta a energia em exatamente `2 a b`. -/
theorem soma_fusao_simples (pre suf : List ℝ) (a b : ℝ) :
    somaLacunas (pre ++ (a + b) :: suf) = somaLacunas (pre ++ a :: b :: suf) := by
  simp [somaLacunas]
  ring

theorem energia_fusao_simples (pre suf : List ℝ) (a b : ℝ) :
    energia (pre ++ (a + b) :: suf) - energia (pre ++ a :: b :: suf) = 2 * a * b := by
  simp only [energia, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

/-- Fusão simultânea de pares isolados: cada elemento de `blocos` é ou uma lacuna intacta `Sum.inl x`,
ou um par adjacente `(a, b)` fundido pelo abate de um sobrevivente `Sum.inr (a, b)`. -/
def expandirAntes (blocos : List (ℝ ⊕ (ℝ × ℝ))) : List ℝ :=
  blocos.flatMap (fun b => match b with
    | Sum.inl x => [x]
    | Sum.inr (a, c) => [a, c])

def expandirDepois (blocos : List (ℝ ⊕ (ℝ × ℝ))) : List ℝ :=
  blocos.flatMap (fun b => match b with
    | Sum.inl x => [x]
    | Sum.inr (a, c) => [a + c])

def somaProdutosAbates (blocos : List (ℝ ⊕ (ℝ × ℝ))) : ℝ :=
  (blocos.map (fun b => match b with
    | Sum.inl _ => (0 : ℝ)
    | Sum.inr (a, c) => a * c)).sum

/-- Preservação exata do comprimento total `L` sob abates isolados. -/
theorem soma_fusao_isolada (blocos : List (ℝ ⊕ (ℝ × ℝ))) :
    somaLacunas (expandirDepois blocos) = somaLacunas (expandirAntes blocos) := by
  induction blocos with
  | nil => simp [somaLacunas, expandirAntes, expandirDepois]
  | cons b t ih =>
    cases b with
    | inl x =>
      simp only [somaLacunas, expandirDepois, expandirAntes, List.flatMap_cons,
        List.singleton_append, List.sum_cons] at ih ⊢
      linarith
    | inr p =>
      rcases p with ⟨a, c⟩
      simp only [somaLacunas, expandirDepois, expandirAntes, List.flatMap_cons,
        List.cons_append, List.nil_append, List.sum_cons] at ih ⊢
      linarith

/-- **Equação exata de Smoluchowski discreta para abates isolados:**
`E(g') − E(g) = 2 ∑_{(a, c) ∈ K} a · c`. -/
theorem energia_fusao_isolada (blocos : List (ℝ ⊕ (ℝ × ℝ))) :
    energia (expandirDepois blocos) - energia (expandirAntes blocos) =
      2 * somaProdutosAbates blocos := by
  induction blocos with
  | nil => simp [energia, expandirAntes, expandirDepois, somaProdutosAbates]
  | cons b t ih =>
    cases b with
    | inl x =>
      simp only [energia, expandirDepois, expandirAntes, somaProdutosAbates,
        List.flatMap_cons, List.singleton_append, List.map_cons, List.sum_cons] at ih ⊢
      linarith
    | inr p =>
      rcases p with ⟨a, c⟩
      simp only [energia, expandirDepois, expandirAntes, somaProdutosAbates,
        List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons] at ih ⊢
      linarith [show (a + c) ^ 2 - (a ^ 2 + c ^ 2) = 2 * (a * c) by ring]

/-- Monotonicidade da energia de coagulação quando todas as lacunas são não-negativas. -/
theorem energia_fusao_isolada_mono (blocos : List (ℝ ⊕ (ℝ × ℝ)))
    (hpos : ∀ b ∈ blocos, match b with | Sum.inl _ => True | Sum.inr (a, c) => 0 ≤ a ∧ 0 ≤ c) :
    energia (expandirAntes blocos) ≤ energia (expandirDepois blocos) := by
  have hnonneg : 0 ≤ somaProdutosAbates blocos := by
    induction blocos with
    | nil => simp [somaProdutosAbates]
    | cons b t ih =>
      simp only [somaProdutosAbates, List.map_cons, List.sum_cons]
      have iht := ih (fun x hx => hpos x (List.mem_cons_of_mem b hx))
      have hb := hpos b (List.mem_cons_self ..)
      cases b with
      | inl _ =>
        simpa [somaProdutosAbates] using iht
      | inr p =>
        rcases p with ⟨a, c⟩
        exact add_nonneg (mul_nonneg hb.1 hb.2) iht
  linarith [energia_fusao_isolada blocos]

/-! ## 4. Piso de Cauchy–Schwarz e critério de sobrevivente -/

/-- Desigualdade de Cauchy–Schwarz para listas de lacunas: `(∑ g_i)² ≤ (#lacunas) · E(g)`. -/
theorem cota_cauchy_schwarz_lacunas (g : List ℝ) :
    (somaLacunas g) ^ 2 ≤ (g.length : ℝ) * energia g := by
  induction g with
  | nil => simp [somaLacunas, energia]
  | cons a t ih =>
    cases t with
    | nil =>
      simp [somaLacunas, energia]
    | cons b t' =>
      set s := b :: t'
      have hlen_pos : (0 : ℝ) < (s.length : ℝ) := by simp [s]; positivity
      simp only [somaLacunas, energia, List.sum_cons, List.length_cons, List.map_cons,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      have hkey : (s.length : ℝ) * (((s.length : ℝ) + 1) *
          (a ^ 2 + (s.map (fun x => x ^ 2)).sum) - (a + s.sum) ^ 2) =
          ((s.length : ℝ) * a - s.sum) ^ 2 +
          ((s.length : ℝ) + 1) * ((s.length : ℝ) * (s.map (fun x => x ^ 2)).sum - s.sum ^ 2) := by
        ring
      have hge0 : 0 ≤ (s.length : ℝ) * (((s.length : ℝ) + 1) *
          (a ^ 2 + (s.map (fun x => x ^ 2)).sum) - (a + s.sum) ^ 2) := by
        rw [hkey]
        have h1 : 0 ≤ ((s.length : ℝ) * a - s.sum) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (s.length : ℝ) * (s.map (fun x => x ^ 2)).sum - s.sum ^ 2 := by linarith
        nlinarith
      nlinarith

/-- Forma explícita: se `E(g) > 0`, então `(#lacunas) ≥ L² / E(g)`. -/
theorem piso_lacunas_div_energia (g : List ℝ) (hE : 0 < energia g) :
    (somaLacunas g) ^ 2 / energia g ≤ (g.length : ℝ) := by
  rw [div_le_iff₀ hE]
  exact cota_cauchy_schwarz_lacunas g

/-- **Não-gelificação implica existência de sobrevivente:**
Se `E(g) < L² / 2`, então `g.length ≥ 2` (isto é, `|S| = g.length − 1 ≥ 1`). -/
theorem nao_gelificacao_implica_sobrevivente (g : List ℝ)
    (hE : energia g < (somaLacunas g) ^ 2 / 2) :
    2 ≤ g.length := by
  have hcs := cota_cauchy_schwarz_lacunas g
  have hlen : (2 : ℝ) ≤ (g.length : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hE0 := energia_nonneg g
    have h1 : (g.length : ℝ) * energia g ≤ 2 * energia g := by nlinarith
    linarith
  exact_mod_cast hlen

/-! ## 5. Critério exponencial de não-gelificação (Gronwall discreto) -/

/-- Produto telescópico exato e cota exponencial de Gronwall:
Se `E_j > 0` e `η_j = (E_{j+1} − E_j) / E_j`, então `E_k = E_0 ∏ (1 + η_j) ≤ E_0 exp(∑ η_j)`. -/
theorem gronwall_energia (E : ℕ → ℝ) (k : ℕ)
    (hpos : ∀ j ≤ k, 0 < E j)
    (hmono : ∀ j < k, E j ≤ E (j + 1)) :
    let η : ℕ → ℝ := fun j => (E (j + 1) - E j) / E j
    E k = E 0 * ∏ j ∈ range k, (1 + η j) ∧
    E k ≤ E 0 * Real.exp (∑ j ∈ range k, η j) := by
  intro η
  have hprod : E k = E 0 * ∏ j ∈ range k, (1 + η j) := by
    induction k with
    | zero => simp
    | succ n ih =>
      have ih' := ih (fun j hj => hpos j (by omega)) (fun j hj => hmono j (by omega))
      rw [prod_range_succ, ← mul_assoc, ← ih']
      have hEn : E n ≠ 0 := (hpos n (by omega)).ne'
      simp only [η]
      field_simp [hEn]
      ring
  refine ⟨hprod, ?_⟩
  rw [hprod, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (hpos 0 (Nat.zero_le k)).le
  apply prod_le_prod
  · intro j hj
    have hj' : j < k := mem_range.1 hj
    have hEj := hpos j (by omega)
    have hmj := hmono j hj'
    have hη : 0 ≤ η j := div_nonneg (by linarith) hEj.le
    linarith
  · intro j _
    linarith [Real.add_one_le_exp (η j)]

/-- **Critério completo de não-gelificação:**
Se `∑_{j < k} η_j < log(L² / (2 E_0))`, então `E_k < L² / 2` (logo `|S_k| ≥ 1`). -/
theorem criterio_nao_gelificacao (E : ℕ → ℝ) (k : ℕ) (L : ℝ)
    (hL : 0 < L)
    (hpos : ∀ j ≤ k, 0 < E j)
    (hmono : ∀ j < k, E j ≤ E (j + 1))
    (hsum : ∑ j ∈ range k, (E (j + 1) - E j) / E j < Real.log (L ^ 2 / (2 * E 0))) :
    E k < L ^ 2 / 2 := by
  have hgron := (gronwall_energia E k hpos hmono).2
  have hE0 : 0 < E 0 := hpos 0 (Nat.zero_le k)
  have harg : 0 < L ^ 2 / (2 * E 0) := by positivity
  have hexp : Real.exp (∑ j ∈ range k, (E (j + 1) - E j) / E j) < L ^ 2 / (2 * E 0) := by
    calc Real.exp (∑ j ∈ range k, (E (j + 1) - E j) / E j)
        < Real.exp (Real.log (L ^ 2 / (2 * E 0))) := Real.exp_lt_exp.2 hsum
      _ = L ^ 2 / (2 * E 0) := Real.exp_log harg
  calc E k ≤ E 0 * Real.exp (∑ j ∈ range k, (E (j + 1) - E j) / E j) := hgron
    _ < E 0 * (L ^ 2 / (2 * E 0)) := mul_lt_mul_of_pos_left hexp hE0
    _ = L ^ 2 / 2 := by field_simp [hE0.ne']

/-! ## 6. Fatoração BBGKY e identidade telescópica de Buchstab -/

/-- **Fatoração exata BBGKY de `η`:**
`η = (|K| / |S|) · (2 média_K(a · c) / média_S(g²))`. -/
theorem fatoracao_bbgky (k_card s_card : ℕ) (soma_ac E : ℝ)
    (hk : k_card ≠ 0) (hs : s_card ≠ 0) (hE : E ≠ 0) :
    (2 * soma_ac) / E =
      ((k_card : ℝ) / (s_card : ℝ)) * ((2 * (soma_ac / (k_card : ℝ))) / (E / (s_card : ℝ))) := by
  have hk' : (k_card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hs' : (s_card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs
  field_simp [hk', hs', hE]

/-- **Identidade telescópica de Buchstab:**
Para qualquer cadeia decrescente de sobreviventes `S_0 ⊇ S_1 ⊇ … ⊇ S_k` com abates
`K_j = S_j \ S_{j+1}`, vale `|S_k| + ∑_{j < k} |K_j| = |S_0|`. -/
theorem buchstab_telescopica {α : Type*} [DecidableEq α] (S : ℕ → Finset α) (k : ℕ)
    (hdec : ∀ j < k, S (j + 1) ⊆ S j) :
    (S k).card + ∑ j ∈ range k, (S j \ S (j + 1)).card = (S 0).card := by
  induction k with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj => hdec j (by omega))
    rw [sum_range_succ]
    have hsub : S (n + 1) ⊆ S n := hdec n (by omega)
    have hcard : (S n \ S (n + 1)).card + (S (n + 1)).card = (S n).card :=
      card_sdiff_add_card_eq_card hsub
    omega

/-! ## 7. Obstrução L¹ em `x = 0`: `∑ |h_p| = 4` (vs. `O(1/p)` na roda) -/

/-- Fator local de média zero da indicadora de sobreviventes em `x = 0` módulo `p`:
`h_p(k) = (2/p − 1_{k = ±1}) / (1 − 2/p)`. -/
noncomputable def hp (p : ℕ) (k : ZMod p) : ℝ :=
  ((2 : ℝ) / p - (if k = 1 ∨ k = -1 then (1 : ℝ) else 0)) / (1 - (2 : ℝ) / p)

private theorem card_pm_one {p : ℕ} (hp5 : 5 ≤ p) :
    letI : NeZero p := ⟨by omega⟩
    (Finset.univ.filter (fun k : ZMod p => k = 1 ∨ k = -1)).card = 2 := by
  letI : NeZero p := ⟨by omega⟩
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := congrArg (· + 1) h
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hfilt : Finset.univ.filter (fun k : ZMod p => k = 1 ∨ k = -1) = {1, -1} := by
    ext k
    simp [mem_insert, mem_singleton]
  rw [hfilt, card_pair hne]

/-- O fator local `h_p` tem média zero em `ZMod p` para todo `p ≥ 5`. -/
theorem soma_hp_zero {p : ℕ} (hp5 : 5 ≤ p) :
    letI : NeZero p := ⟨by omega⟩
    ∑ k : ZMod p, hp p k = 0 := by
  letI : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hden : (1 : ℝ) - 2 / (p : ℝ) ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
    have : (2 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).2 this
    linarith
  unfold hp
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_boole,
    card_pm_one hp5]
  field_simp [hp_pos.ne', hden]
  ring

/-- **Teorema de Obstrução L¹ em `x = 0`:**
Para todo `p ≥ 5`, `∑_{k : ZMod p} |h_p(k)| = 4` (constante `O(1)`, não `O(1/p)`). -/
theorem norma_L1_hp_eq_quatro {p : ℕ} (hp5 : 5 ≤ p) :
    letI : NeZero p := ⟨by omega⟩
    ∑ k : ZMod p, |hp p k| = 4 := by
  letI : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h2ltp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hden_pos : 0 < (1 : ℝ) - 2 / (p : ℝ) := by
    have : (2 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).2 h2ltp
    linarith
  have hval : ∀ k : ZMod p, |hp p k| =
      if k = 1 ∨ k = -1 then (1 : ℝ) else (2 / (p : ℝ)) / (1 - 2 / (p : ℝ)) := by
    intro k
    unfold hp
    split_ifs with hk
    · have hnum : (2 : ℝ) / (p : ℝ) - 1 = -(1 - 2 / (p : ℝ)) := by ring
      rw [hnum, abs_div, abs_neg, abs_of_pos hden_pos, div_self hden_pos.ne']
    · rw [sub_zero, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) / (p : ℝ)),
        abs_of_pos hden_pos]
  rw [sum_congr rfl (fun k _ => hval k)]
  have hsplit : ∑ k : ZMod p,
      (if k = 1 ∨ k = -1 then (1 : ℝ) else (2 / (p : ℝ)) / (1 - 2 / (p : ℝ))) =
      ((Finset.univ.filter (fun k : ZMod p => k = 1 ∨ k = -1)).card : ℝ) * 1 +
      ((Finset.univ.filter (fun k : ZMod p => ¬(k = 1 ∨ k = -1))).card : ℝ) *
        ((2 / (p : ℝ)) / (1 - 2 / (p : ℝ))) := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsplit]
  have hc1 := card_pm_one hp5
  have hc2 : (Finset.univ.filter (fun k : ZMod p => ¬(k = 1 ∨ k = -1))).card = p - 2 := by
    have htot := card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun k : ZMod p => k = 1 ∨ k = -1)
    rw [card_univ, ZMod.card, hc1] at htot
    omega
  rw [hc1, hc2]
  have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  rw [hcast]
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hp_pos.ne', hden_pos.ne', hp2]
  ring

/-! ## 8. Conflito de escalas do descascamento CRT em `x = 0` -/

/-- Primorial `P(H) = ∏_{p ≤ H, p primo} p`. -/
def primorial (H : ℕ) : ℕ :=
  ∏ p ∈ (Ioc 0 H).filter Nat.Prime, p

theorem primorial_pos (H : ℕ) : 0 < primorial H := by
  unfold primorial
  apply Finset.prod_pos
  intro p hp
  exact (mem_Ioc.1 (mem_filter.1 hp).1).1

theorem log_primorial_eq_theta (H : ℕ) :
    Real.log (primorial H : ℝ) = Chebyshev.theta H := by
  unfold primorial Chebyshev.theta
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Ioc, Nat.floor_natCast]
  · intro p hp
    have h0 : 0 < p := (mem_Ioc.1 (mem_filter.1 hp).1).1
    exact Nat.cast_ne_zero.2 h0.ne'

/-- Cota inferior linear explícita de Chebyshev: para `H ≥ 160000`, `H / 4 ≤ Chebyshev.theta H`. -/
theorem theta_ge_quarto {H : ℕ} (hH : 160000 ≤ H) :
    (H : ℝ) / 4 ≤ Chebyshev.theta H := by
  have hge := Chebyshev.theta_ge H
  have hHR : (160000 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  set s := Real.sqrt (H : ℝ) with hs_def
  set u := Real.sqrt s with hu_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (H : ℝ) := Real.sq_sqrt hHpos.le
  have hu_sq : u ^ 2 = s := Real.sq_sqrt hs0
  have hu4 : u ^ 4 = (H : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hu_sq]
      _ = (H : ℝ) := hs_sq
  have hu20 : (20 : ℝ) ≤ u := by
    have h1 : (400 : ℝ) ≤ s := by
      have : (400 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; linarith
      nlinarith
    have : (20 : ℝ) ^ 2 ≤ u ^ 2 := by rw [hu_sq]; linarith
    nlinarith
  have hupos : 0 < u := by linarith
  have hlogH : Real.log (H : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
    linarith
  have hlogH1 : Real.log ((H : ℝ) + 1) ≤ Real.log 2 + 4 * u := by
    have hle : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith
    calc Real.log ((H : ℝ) + 1) ≤ Real.log (2 * (H : ℝ)) :=
          Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log (H : ℝ) := Real.log_mul (by norm_num) hHpos.ne'
      _ ≤ Real.log 2 + 4 * u := by linarith
  have hsqrt_log : 2 * s * Real.log (H : ℝ) ≤ (2 / 5 : ℝ) * (H : ℝ) := by
    have h1 : 2 * s * Real.log (H : ℝ) ≤ 2 * u ^ 2 * (4 * u) := by
      rw [hu_sq]
      exact mul_le_mul_of_nonneg_left hlogH (by linarith)
    have h2 : 20 * (8 * u ^ 3) ≤ 8 * u ^ 4 := by nlinarith [hu20]
    rw [hu4] at h2
    linarith
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hu_le_H : 4 * u ≤ (1 / 100 : ℝ) * (H : ℝ) := by
    have hpow3 : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
    have : 20 ^ 3 * u ≤ u ^ 4 := by nlinarith [hupos, hpow3]
    rw [hu4] at this
    linarith
  nlinarith [hge, hlogH1, hsqrt_log, hu_le_H, hlog2_gt, hlog2_lt, hHR]

/-- **Teto do descascamento CRT em `x = 0`:**
Se `H ≥ 160000` e `P(H) ≤ z²`, então `H ≤ 8 log z`. -/
theorem teto_crt_em_x0 {H z : ℕ} (hH : 160000 ≤ H) (hP : primorial H ≤ z ^ 2) :
    (H : ℝ) ≤ 8 * Real.log (z : ℝ) := by
  have h1 : (H : ℝ) / 4 ≤ Real.log (primorial H : ℝ) := by
    rw [log_primorial_eq_theta]
    exact theta_ge_quarto hH
  have hPpos : (0 : ℝ) < (primorial H : ℝ) := by exact_mod_cast primorial_pos H
  have hPR : (primorial H : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) := by exact_mod_cast hP
  have h2 : Real.log (primorial H : ℝ) ≤ 2 * Real.log (z : ℝ) := by
    calc Real.log (primorial H : ℝ) ≤ Real.log ((z ^ 2 : ℕ) : ℝ) := Real.log_le_log hPpos hPR
      _ = Real.log ((z : ℝ) ^ 2) := by push_cast; rfl
      _ = 2 * Real.log (z : ℝ) := by rw [Real.log_pow]; norm_num
  linarith

/-- **Teorema de Conflito de Escalas do Descascamento CRT em `x = 0`:**
Para toda constante `c > 0`, existe `z₀` tal que, para todo `z ≥ z₀`, nenhum `H : ℕ`
satisfaz simultaneamente `c · (log z)² ≤ H` (Passos 1–2) e `P(H) ≤ z²` (Passo 3 CRT em `(z, z²)`). -/
theorem conflito_escalas_crt {c : ℝ} (hc : 0 < c) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ H : ℕ,
      ¬ (c * (Real.log (z : ℝ)) ^ 2 ≤ (H : ℝ) ∧ primorial H ≤ z ^ 2) := by
  set M : ℝ := max (8 / c + 1) (Real.sqrt (160000 / c) + 1)
  refine ⟨Nat.ceil (Real.exp M) + 1, ?_⟩
  intro z hz H ⟨hlow, hP⟩
  have hz1 : 1 ≤ z := by omega
  have hMpos : 0 < M := by
    have : 0 < 8 / c + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hexp_le : Real.exp M ≤ (z : ℝ) := by
    have h1 : (Nat.ceil (Real.exp M) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp M) ≤ z)
    exact le_trans (Nat.le_ceil _) h1
  have hlogz : M ≤ Real.log (z : ℝ) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos M) hexp_le
  have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hMpos hlogz
  have hM1 : 8 / c + 1 ≤ Real.log (z : ℝ) := le_trans (le_max_left _ _) hlogz
  have hM2 : Real.sqrt (160000 / c) ≤ Real.log (z : ℝ) := by
    have : Real.sqrt (160000 / c) + 1 ≤ Real.log (z : ℝ) := le_trans (le_max_right _ _) hlogz
    linarith
  have hsq : 160000 / c ≤ (Real.log (z : ℝ)) ^ 2 := by
    have h0 : 0 ≤ (160000 : ℝ) / c := by positivity
    calc 160000 / c = (Real.sqrt (160000 / c)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (Real.log (z : ℝ)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (160000 / c), hM2]
  have hH_ge_R : (160000 : ℝ) ≤ (H : ℝ) := by
    have hmul : 160000 ≤ c * (Real.log (z : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hc.le
      have hcc : c * (160000 / c) = 160000 := by field_simp [hc.ne']
      linarith
    linarith
  have hH_ge : 160000 ≤ H := by exact_mod_cast hH_ge_R
  have hup := teto_crt_em_x0 hH_ge hP
  have hcontra : c * Real.log (z : ℝ) ≤ 8 := by
    nlinarith [hlow, hup, hlogz_pos]
  have hgt : 8 < c * Real.log (z : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM1 hc.le
    have hcc : c * (8 / c + 1) = 8 + c := by field_simp [hc.ne']
    linarith
  linarith

end CoagulacaoX0

