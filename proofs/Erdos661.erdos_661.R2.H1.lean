import OMAReductions.R_Erdos661_erdos_661_R2
import Mathlib

open Filter Asymptotics EuclideanGeometry
open scoped Classical

lemma exists_cross_config_661 (n : ℕ) :
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B := by
  obtain ⟨Q, hQ⟩ := Infinite.exists_subset_card_eq ℝ² (2 * n)
  obtain ⟨A, hAQ, hA⟩ := Finset.exists_subset_card_eq (show n ≤ Q.card by omega)
  refine ⟨A, Q \ A, hA, ?_, Finset.disjoint_sdiff⟩
  rw [Finset.card_sdiff_of_subset hAQ]
  omega

lemma crossDistanceSet_mono_661 {A B A' B' : Finset ℝ²} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Erdos661.crossDistanceSet A' B' ⊆ Erdos661.crossDistanceSet A B := by
  unfold Erdos661.crossDistanceSet
  apply Finset.image_subset_image
  intro p hp
  rw [Finset.mem_product] at hp ⊢
  exact ⟨hA hp.1, hB hp.2⟩

lemma minimalCrossDistances_mono_661 {m n : ℕ} (hmn : m ≤ n) :
    Erdos661.minimalCrossDistances ℝ² m ≤ Erdos661.minimalCrossDistances ℝ² n := by
  obtain ⟨A0, B0, hA0, hB0, hd0⟩ := exists_cross_config_661 n
  obtain ⟨A, B, hA, hB, hd, hqA⟩ := Nat.sInf_mem (s := {r : ℕ | ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = r})
    ⟨_, A0, B0, hA0, hB0, hd0, rfl⟩
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (show m ≤ A.card by omega)
  obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
  have hd' : Disjoint A' B' := hd.mono hA'A hB'B
  have hsub : Erdos661.crossDistanceSet A' B' ⊆ Erdos661.crossDistanceSet A B :=
    crossDistanceSet_mono_661 hA'A hB'B
  have hcard : (Erdos661.crossDistanceSet A' B').card ≤ (Erdos661.crossDistanceSet A B).card :=
    Finset.card_le_card hsub
  have hmle : Erdos661.minimalCrossDistances ℝ² m ≤ (Erdos661.crossDistanceSet A' B').card :=
    Nat.sInf_le ⟨A', B', hA', hB', hd', rfl⟩
  exact hmle.trans (hcard.trans_eq hqA)

lemma erdos661_log_le_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by
  have hxlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hxltR : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hxlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hlt := Real.log_lt_log hn0 hxltR
  have hp : Real.log (((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ)) =
      (Nat.log 2 n + 1 : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlt2 := hp ▸ hlt
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hpos : 0 < (Nat.log 2 n + 1 : ℝ) := by positivity
  nlinarith

lemma erdos661_envelope {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) / Real.sqrt ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      2 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
  let k : ℕ := Nat.log 2 n + 1
  have hn0 : 0 < n := by omega
  have hpow : 2 ^ k ≤ 2 * n := by
    dsimp [k]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (x := n) (by omega))
  have hpowR : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpow
  have hlogle : Real.log (n : ℝ) ≤ (k : ℝ) := by
    dsimp [k]
    simpa [Nat.cast_add] using erdos661_log_le_scale hn
  have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt hlogle
  have hkpos : (0 : ℝ) < k := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hn)
  have hsqrtlogpos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hlogpos
  calc ((2 ^ k : ℕ) : ℝ) / Real.sqrt (k : ℝ)
      ≤ (2 * (n : ℝ)) / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_right hpowR (Real.sqrt_nonneg _)
    _ ≤ (2 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsqrtlogpos hsqrt

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R2.H1 := by
  intro n hn
  dsimp only
  constructor
  · have hk : n ≤ 2 ^ (Nat.log 2 n + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      omega
    exact minimalCrossDistances_mono_661 hk
  · simpa [Nat.cast_pow] using erdos661_envelope hn
