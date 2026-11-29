import OMAReductions.R_Erdos1057_erdos_1057_R1
import Mathlib

open Nat Real Filter Set
open scoped Topology Classical

lemma carmichael_counting_mono : Monotone Erdos1057.carmichaelCounting := by
  intro x y hxy
  unfold Erdos1057.carmichaelCounting
  have hfin : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ y}.Finite := by
    refine (finite_Iic ⌈y⌉₊).subset ?_
    intro n hn
    have hnle : (n : ℝ) ≤ (⌈y⌉₊ : ℝ) := hn.2.trans (Nat.le_ceil y)
    exact_mod_cast hnle
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆
      {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ y} := by
    intro n hn
    exact ⟨hn.1, hn.2.trans hxy⟩
  exact_mod_cast (Set.ncard_le_ncard hsub hfin)

lemma carmichael_counting_dyadic (m : ℕ) :
    Erdos1057.carmichaelCounting ((2 ^ m : ℕ) : ℝ) =
      (((Finset.Iic (2 ^ m)).filter IsCarmichael).card : ℝ) := by
  unfold Erdos1057.carmichaelCounting
  have hset : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)} =
      (((Finset.Iic (2 ^ m)).filter IsCarmichael : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Iic, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hc, hn⟩
      exact ⟨by exact_mod_cast hn, hc⟩
    · rintro ⟨hn, hc⟩
      exact ⟨hc, by exact_mod_cast hn⟩
  rw [hset, Set.ncard_coe_finset]

lemma carmichael_counting_upper {x : ℝ} (hx : 1 ≤ x) :
    Erdos1057.carmichaelCounting x ≤ 3 * x := by
  unfold Erdos1057.carmichaelCounting
  have hfin : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
    refine (finite_Iic ⌈x⌉₊).subset ?_
    intro n hn
    have hnle : (n : ℝ) ≤ (⌈x⌉₊ : ℝ) := hn.2.trans (Nat.le_ceil x)
    exact_mod_cast hnle
  have hcard : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard ≤ (Set.Iic ⌈x⌉₊).ncard := by
    apply Set.ncard_le_ncard _ (finite_Iic ⌈x⌉₊)
    intro n hn
    have hnle : (n : ℝ) ≤ (⌈x⌉₊ : ℝ) := hn.2.trans (Nat.le_ceil x)
    exact_mod_cast hnle
  have hIic : (Set.Iic ⌈x⌉₊ : Set ℕ) = ((Finset.Iic ⌈x⌉₊ : Finset ℕ) : Set ℕ) := by
    ext n
    simp
  rw [hIic, Set.ncard_coe_finset, Nat.card_Iic] at hcard
  have hceil : (⌈x⌉₊ : ℝ) + 1 ≤ 3 * x := by
    have hc : (⌈x⌉₊ : ℝ) ≤ x + 1 := (ceil_lt_add_one (show 0 ≤ x by linarith)).le
    nlinarith
  have hcardR : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (⌈x⌉₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  nlinarith

lemma dyadic_floor_le {x : ℝ} (hx : 1 ≤ x) :
    ((2 ^ ⌊Real.logb 2 x⌋₊ : ℕ) : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlog_nonneg
  have hr : (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x :=
    (Real.le_logb_iff_rpow_le (b := (2 : ℝ)) (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
      (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le
  rw [Real.rpow_natCast] at hr
  simpa using hr

lemma dyadic_floor_succ_gt {x : ℝ} (hx : 1 ≤ x) :
    x < ((2 ^ (⌊Real.logb 2 x⌋₊ + 1) : ℕ) : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
      (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1) (by norm_num : (1 : ℝ) < 2) hx0).1 hlt
  have he : (⌊Real.logb 2 x⌋₊ : ℝ) + 1 = ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast] at hr
  simpa using hr

lemma dyadic_floor_tendsto :
    Tendsto (fun x : ℝ => ⌊Real.logb 2 x⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2))

lemma carmichael_log_dyadic_lower {K m : ℕ} (hK : 1 ≤ K)
    (h : 2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K) :
    (m * (K - 1) : ℝ) * Real.log 2 ≤
      (K : ℝ) * Real.log ((((Finset.Iic (2 ^ m)).filter IsCarmichael).card : ℝ)) := by
  have hpos : (0 : ℝ) < (((2 ^ (m * (K - 1)) : ℕ) : ℝ)) := by positivity
  have hle : (((2 ^ (m * (K - 1)) : ℕ) : ℝ)) ≤
      (((((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K : ℕ) : ℝ) := by
    exact_mod_cast h
  have hl := Real.log_le_log hpos hle
  simp only [Nat.cast_pow, Real.log_pow] at hl
  rw [Nat.cast_mul, Nat.cast_sub hK] at hl
  simpa using hl

lemma carmichael_ratio_lower_pointwise {x : ℝ} (hx : 1 < x) {K : ℕ} (hK : 1 ≤ K)
    (hlower : 2 ^ (⌊Real.logb 2 x⌋₊ * (K - 1)) ≤
      (((Finset.Iic (2 ^ ⌊Real.logb 2 x⌋₊)).filter IsCarmichael).card) ^ K) :
    ((⌊Real.logb 2 x⌋₊ : ℝ) / ((⌊Real.logb 2 x⌋₊ : ℝ) + 1)) * (((K : ℝ) - 1) / K) ≤
      Real.log (Erdos1057.carmichaelCounting x) / Real.log x := by
  let m : ℕ := ⌊Real.logb 2 x⌋₊
  let cm : ℕ := (((Finset.Iic (2 ^ m)).filter IsCarmichael).card)
  have hlower' : 2 ^ (m * (K - 1)) ≤ cm ^ K := hlower
  have hcmpow : 0 < cm ^ K :=
    lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hlower'
  have hcmpos : 0 < cm := (pow_pos_iff (by omega : K ≠ 0)).mp hcmpow
  have hx1 : 1 ≤ x := hx.le
  have hmono : (cm : ℝ) ≤ Erdos1057.carmichaelCounting x := by
    have h := carmichael_counting_mono (dyadic_floor_le (x := x) hx1)
    rwa [carmichael_counting_dyadic m] at h
  have hcmposR : (0 : ℝ) < cm := by exact_mod_cast hcmpos
  have hlogcmp : Real.log cm ≤ Real.log (Erdos1057.carmichaelCounting x) :=
    Real.log_le_log hcmposR hmono
  have hloglow := carmichael_log_dyadic_lower (m := m) (K := K) hK hlower'
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hK
  have hbase : ((m : ℝ) * ((K : ℝ) - 1) / (K : ℝ)) * Real.log 2 ≤ Real.log cm := by
    have hdiv : ((m : ℝ) * ((K : ℝ) - 1) * Real.log 2) / (K : ℝ) ≤ Real.log cm := by
      rw [div_le_iff₀ hKposR]
      nlinarith [hloglow]
    convert hdiv using 1
    ring
  have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx
  have hlogxpos : 0 < Real.log x := Real.log_pos hx
  have hxlt := dyadic_floor_succ_gt (x := x) hx1
  have hlogxlt : Real.log x < ((m : ℝ) + 1) * Real.log 2 := by
    have hlt := Real.log_lt_log hx0 hxlt
    have hp : Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) = ((m : ℝ) + 1) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    rwa [hp] at hlt
  let q : ℝ := ((m : ℝ) / ((m : ℝ) + 1)) * (((K : ℝ) - 1) / K)
  have hq_nonneg : 0 ≤ q := by
    have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKm1 : 0 ≤ (K : ℝ) - 1 := by linarith
    dsimp [q]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg hKm1 hKposR.le)
  have hqeq : q * (((m : ℝ) + 1) * Real.log 2) =
      ((m : ℝ) * ((K : ℝ) - 1) / (K : ℝ)) * Real.log 2 := by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKposR
    dsimp [q]
    field_simp
  have hmain : q * Real.log x ≤ Real.log (Erdos1057.carmichaelCounting x) := by
    calc q * Real.log x ≤ q * (((m : ℝ) + 1) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogxlt.le hq_nonneg
      _ = ((m : ℝ) * ((K : ℝ) - 1) / (K : ℝ)) * Real.log 2 := hqeq
      _ ≤ Real.log cm := hbase
      _ ≤ Real.log (Erdos1057.carmichaelCounting x) := hlogcmp
  exact (le_div_iff₀ hlogxpos).2 hmain

lemma carmichael_ratio_upper_pointwise {x : ℝ} (hx : 1 < x)
    (hCpos : 0 < Erdos1057.carmichaelCounting x) :
    Real.log (Erdos1057.carmichaelCounting x) / Real.log x ≤
      1 + Real.log 3 / Real.log x := by
  have hupper := carmichael_counting_upper (x := x) hx.le
  have hlogle : Real.log (Erdos1057.carmichaelCounting x) ≤ Real.log (3 * x) :=
    Real.log_le_log hCpos hupper
  have hlogxpos : 0 < Real.log x := Real.log_pos hx
  have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx
  have hm : Real.log (3 * x) = Real.log 3 + Real.log x := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx0)]
  calc Real.log (Erdos1057.carmichaelCounting x) / Real.log x
      ≤ Real.log (3 * x) / Real.log x :=
        div_le_div_of_nonneg_right hlogle hlogxpos.le
    _ = (Real.log 3 + Real.log x) / Real.log x := by rw [hm]
    _ = 1 + Real.log 3 / Real.log x := by
        field_simp [ne_of_gt hlogxpos]
        ring

lemma carmichael_counting_pos_pointwise {x : ℝ} (hx : 1 ≤ x)
    (hlower : 2 ^ (⌊Real.logb 2 x⌋₊ * (1 - 1)) ≤
      (((Finset.Iic (2 ^ ⌊Real.logb 2 x⌋₊)).filter IsCarmichael).card) ^ 1) :
    0 < Erdos1057.carmichaelCounting x := by
  let m : ℕ := ⌊Real.logb 2 x⌋₊
  let cm : ℕ := (((Finset.Iic (2 ^ m)).filter IsCarmichael).card)
  have hlower' : 2 ^ (m * (1 - 1)) ≤ cm ^ 1 := hlower
  have hcmpow : 0 < cm ^ 1 :=
    lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hlower'
  have hcmpos : 0 < cm := (pow_pos_iff (by norm_num : (1 : ℕ) ≠ 0)).mp hcmpow
  have hmono : (cm : ℝ) ≤ Erdos1057.carmichaelCounting x := by
    have h := carmichael_counting_mono (dyadic_floor_le (x := x) hx)
    rwa [carmichael_counting_dyadic m] at h
  have hcmposR : (0 : ℝ) < cm := by exact_mod_cast hcmpos
  exact lt_of_lt_of_le hcmposR hmono

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_R1.H1 := by
  intro hyp
  rw [tendsto_order]
  constructor
  · intro a ha
    have hapos : 0 < 1 - a := sub_pos.mpr ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hapos
    let K : ℕ := n + 1
    have hK : 1 ≤ K := by omega
    have haK : a < ((K : ℝ) - 1) / K := by
      have hKpos : (0 : ℝ) < K := by positivity
      have hrecip : 1 / (K : ℝ) < 1 - a := by simpa [K] using hn
      have h1 : a < 1 - 1 / (K : ℝ) := by linarith
      have heq : 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / K := by
        field_simp [ne_of_gt hKpos]
      rwa [heq] at h1
    obtain ⟨M, hM⟩ := hyp K hK
    have hfirst : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have hseq : Tendsto (fun m : ℕ =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (((K : ℝ) - 1) / K)) atTop
        (𝓝 (((K : ℝ) - 1) / K)) := by
      simpa using hfirst.mul tendsto_const_nhds
    have hqev_m : ∀ᶠ m : ℕ in atTop,
        a < ((m : ℝ) / ((m : ℝ) + 1)) * (((K : ℝ) - 1) / K) :=
      hseq.eventually (Ioi_mem_nhds haK)
    have hqev_x := dyadic_floor_tendsto.eventually hqev_m
    have hlowev_x := dyadic_floor_tendsto.eventually (eventually_ge_atTop M)
    filter_upwards [hqev_x, hlowev_x, eventually_gt_atTop (1 : ℝ)] with x hq hm hx
    have hlower := hM ⌊Real.logb 2 x⌋₊ hm
    have hpoint := carmichael_ratio_lower_pointwise hx hK hlower
    exact lt_of_lt_of_le hq hpoint
  · intro b hb
    have hb1 : 0 < b - 1 := sub_pos.mpr hb
    have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hsmall : Tendsto (fun x : ℝ => Real.log 3 / Real.log x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (Real.log 3)
    have hsmall_ev := hsmall.eventually (Iio_mem_nhds hb1)
    obtain ⟨M1, hM1⟩ := hyp 1 le_rfl
    have hposfloor := dyadic_floor_tendsto.eventually (eventually_ge_atTop M1)
    filter_upwards [hsmall_ev, hposfloor, eventually_gt_atTop (1 : ℝ)] with x hs hm hx
    have hlower1 := hM1 ⌊Real.logb 2 x⌋₊ hm
    have hpos := carmichael_counting_pos_pointwise hx.le hlower1
    have hu := carmichael_ratio_upper_pointwise hx hpos
    nlinarith
