import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1
import Mathlib

open Filter

lemma erdos142_key_inequality (m i j : ℕ) (hm : 0 < m)
    (hi : m * (2 * m + 1) ≤ i) (hij : (m + 1) * j ≤ i + m) :
    ((2 * (m : ℝ) + 1) / (2 * m)) * (m : ℝ) * (j : ℝ) ≤ (i : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let c : ℝ := (2 * (m : ℝ) + 1) / (2 * m)
  let q : ℝ := c * (m : ℝ) / ((m : ℝ) + 1)
  have hqeq : q = (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by
    dsimp [q, c]
    field_simp
  have hqnonneg : 0 ≤ q := by
    dsimp [q, c]
    positivity
  have hijR : ((m + 1 : ℕ) * j : ℝ) ≤ (i + m : ℕ) := by exact_mod_cast hij
  have hijR' : (((m : ℝ) + 1) * (j : ℝ)) ≤ (i : ℝ) + m := by
    norm_num at hijR ⊢
    exact hijR
  have hqscale : q * (((m : ℝ) + 1) * (j : ℝ)) ≤ q * ((i : ℝ) + m) :=
    mul_le_mul_of_nonneg_left hijR' hqnonneg
  have hqidem : q * (((m : ℝ) + 1) * (j : ℝ)) = c * (m : ℝ) * (j : ℝ) := by
    dsimp [q]
    field_simp
  have hqbound : q * ((i : ℝ) + m) ≤ (i : ℝ) := by
    rw [hqeq]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
    have hiR : (m : ℝ) * (2 * m + 1) ≤ i := by exact_mod_cast hi
    nlinarith
  have hmain : c * (m : ℝ) * (j : ℝ) ≤ i := by
    rw [← hqidem]
    exact hqscale.trans hqbound
  simpa [c] using hmain

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H2 := by
  intro m hm
  let c : ℝ := (2 * (m : ℝ) + 1) / (2 * m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith
  refine ⟨c, hc1, eventually_atTop.mpr ⟨m * (2 * m + 1), fun i hi => ?_⟩⟩
  intro j N hNpos hijlo hij hNexp
  have hkey0 := erdos142_key_inequality m i j hm hi hij
  have hkey : ((m * j : ℕ) : ℝ) * c ≤ (i : ℝ) := by
    have h := hkey0
    have hmcast : ((m * j : ℕ) : ℝ) = (m : ℝ) * j := by norm_num
    rw [hmcast]
    dsimp [c] at h ⊢
    nlinarith [h]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogle : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (m * j) := by
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have h := Real.log_le_log hNposR hNexp
    rwa [Real.log_exp] at h
  have hpow1 : (Real.log (N : ℝ)) ^ c ≤ ((2 : ℝ) ^ (m * j)) ^ c :=
    Real.rpow_le_rpow hlog_nonneg hlogle hcpos.le
  have hp2eq : ((2 : ℝ) ^ (m * j)) ^ c = (2 : ℝ) ^ (((m * j : ℕ) : ℝ) * c) := by
    exact (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) (m * j) c).symm
  have hpow2 : (2 : ℝ) ^ (((m * j : ℕ) : ℝ) * c) ≤ (2 : ℝ) ^ (i : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hkey
  have hfinal : (Real.log (N : ℝ)) ^ c ≤ (2 : ℝ) ^ (i : ℝ) := by
    rw [hp2eq] at hpow1
    exact hpow1.trans hpow2
  simpa using hfinal
