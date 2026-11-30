import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H4.R1 of step Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H4
-- Credit: @arthurpham

/-!
# Pell-square cases for large odd crystal multipliers

The Vieta square lemma is proved once here for the two crystal pairs.  The
large-multiplier coprime case then splits into the two small-component Pell
case, the two product-component Pell case, and the mixed Pell cases.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1_H4_R1

private theorem odd_shifted_eq_one_vieta (x : ℕ) :
    ∀ y q : ℕ, Odd x → Odd y → x ≤ y →
      ((x : ℤ) + y - 2)^2 = (q : ℤ)*x*y → x = 1 ∧ y = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y q hx hy hxy he
    have hxpos : 0 < x := by obtain ⟨k, hk⟩ := hx; omega
    have hypos : (0 : ℤ) < y := by exact_mod_cast (show 0 < y by omega)
    by_cases h1 : x = 1
    · subst x
      have hdiv : (y : ℤ) ∣ 1 := ⟨(q : ℤ) - y + 2, by
        push_cast at he
        linear_combination he⟩
      exact ⟨rfl, by exact_mod_cast (Int.eq_one_of_dvd_one hypos.le hdiv)⟩
    have hx3 : (3 : ℤ) ≤ x := by
      obtain ⟨k, hk⟩ := hx
      exact_mod_cast (show 3 ≤ x by omega)
    let z : ℤ := ((q : ℤ)-2)*x+4-y
    have hzprod : (y : ℤ)*z = ((x : ℤ)-2)^2 := by
      dsimp [z]
      linear_combination -he
    have hzpos : 0 < z := by
      by_contra hz
      have hn := mul_nonpos_of_nonneg_of_nonpos hypos.le (le_of_not_gt hz)
      rw [hzprod] at hn
      have hp : 0 < ((x : ℤ)-2)^2 := pow_pos (by omega) _
      linarith
    have hxz : z < x := by
      have hsq : ((x : ℤ)-2)^2 < (x : ℤ)*x := by linarith [show (x : ℤ) ≥ 3 from hx3]
      have hxy' : (x : ℤ) ≤ y := by exact_mod_cast hxy
      have hb := hsq.trans_le (mul_le_mul_of_nonneg_left hxy' (by positivity : (0 : ℤ) ≤ x))
      have hzle : (y : ℤ)*z < y*x := by rw [hzprod, mul_comm (y : ℤ) x]; exact hb
      exact lt_of_mul_lt_mul_left hzle hypos.le
    have hroot : ((x : ℤ)+z-2)^2 = (q : ℤ)*x*z := by
      dsimp only [z]
      linear_combination he
    let t := z.toNat
    have ht : (t : ℤ) = z := Int.toNat_of_nonneg hzpos.le
    have htz : t < x := by exact_mod_cast (show (t : ℤ) < x by rwa [ht])
    have htodd : Odd t := by
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      have hpx := congrArg (fun a : ℤ => a % 2) hzprod
      rw [← ht, Int.mul_emod, pow_two, Int.mul_emod ((x : ℤ)-2) ((x : ℤ)-2)] at hpx
      have hxx : (x : ℤ) % 2 = 1 := by exact_mod_cast (show x % 2 = 1 by omega)
      have hyy : (y : ℤ) % 2 = 1 := by exact_mod_cast (show y % 2 = 1 by omega)
      have hsub : ((x : ℤ)-2) % 2 = 1 := by omega
      rw [hyy, hsub] at hpx
      simp at hpx
      have : t % 2 = 1 := by exact_mod_cast hpx
      exact ⟨t/2, by omega⟩
    have htroot : ((t : ℤ)+x-2)^2 = (q : ℤ)*t*x := by
      rw [ht]
      linear_combination hroot
    exact (h1 (ih t htz x q htodd hx htz.le htroot).2).elim

private theorem odd_components_vieta {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hd : (a+1)*(b+1) ∣ (a+b)^2) : Odd a ∧ Odd b := by
  obtain ⟨q, hq⟩ := hd
  have mixed {x y : ℕ} (hex : Even x) (hoy : Odd y)
      (he : (x+y)^2 = (x+1)*(y+1)*q) : False := by
    have ho : Odd ((x+y)^2) := (hex.add_odd hoy).pow
    obtain ⟨k, hk⟩ := hoy
    have hev : Even ((x+y)^2) := ⟨(x+1)*(k+1)*q, by
      rw [he, hk]
      ring⟩
    obtain ⟨u, hu⟩ := ho
    obtain ⟨v, hv⟩ := hev
    omega
  rcases Nat.even_or_odd a with hae | hao
  · rcases Nat.even_or_odd b with hbe | hbo
    · have hsa : Odd (a+1) := by obtain ⟨k,hk⟩ := hae; exact ⟨k, by omega⟩
      have hsb : Odd (b+1) := by obtain ⟨k,hk⟩ := hbe; exact ⟨k, by omega⟩
      have hq' : (((a+1 : ℕ) : ℤ)+(b+1 : ℕ)-2)^2 =
          (q : ℤ)*(a+1 : ℕ)*(b+1 : ℕ) := by
        push_cast
        have hqz : ((a : ℤ)+b)^2 = (a+1)*(b+1)*q := by exact_mod_cast hq
        linear_combination hqz
      have h := (odd_shifted_eq_one_vieta (a+1) (b+1) q hsa hsb (by omega) hq').1
      omega
    · exact (mixed hae hbo hq).elim
  · rcases Nat.even_or_odd b with hbe | hbo
    · exact (mixed hbe hao (by simpa only [add_comm b a, mul_comm (b+1) (a+1)] using hq)).elim
    · exact ⟨hao,hbo⟩

private lemma sq_dvd_vieta {w m : ℕ} (hw : 0 < w) (h : w * w ∣ m * m) : w ∣ m := by
  let g := Nat.gcd w m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hw
  have hcop : Nat.Coprime (w / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg
  have hw_eq : g * (w / g) = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w m)
  have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right w m)
  have hmul : (g * g) * ((w / g) * (w / g)) ∣ (g * g) * ((m / g) * (m / g)) := by
    have e1 : (g * g) * ((w / g) * (w / g)) = (g * (w / g)) * (g * (w / g)) := by ring
    have e2 : (g * g) * ((m / g) * (m / g)) = (g * (m / g)) * (g * (m / g)) := by ring
    rwa [e1, e2, hw_eq, hm_eq]
  have hdvd1 : (w / g) * (w / g) ∣ (m / g) * (m / g) :=
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hg hg)).mp hmul
  have hdvd2 : w / g ∣ (m / g) * (m / g) := dvd_trans ⟨w / g, rfl⟩ hdvd1
  have hdvd3 : w / g ∣ m / g := hcop.dvd_of_dvd_mul_right hdvd2
  have hdvd4 : w / g ∣ 1 := by
    have h1 : w / g ∣ Nat.gcd (w / g) (m / g) := Nat.dvd_gcd dvd_rfl hdvd3
    rwa [hcop.gcd_eq_one] at h1
  have hw1 : w / g = 1 := Nat.eq_one_of_dvd_one hdvd4
  rw [hw1, mul_one] at hw_eq
  rw [← hw_eq]
  exact Nat.gcd_dvd_right w m

private lemma vieta_step_vieta {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hdvd : x * y ∣ (x + y - 1) ^ 2)
    (ih : ∀ x' y' : ℕ, x' + y' < x + y → 1 ≤ x' → 1 ≤ y' →
      x' * y' ∣ (x' + y' - 1) ^ 2 → (∃ u : ℕ, x' = u ^ 2) ∨ (∃ v : ℕ, y' = v ^ 2)) :
    (∃ u : ℕ, x = u ^ 2) ∨ (∃ v : ℕ, y = v ^ 2) := by
  by_cases hy1 : y = 1
  · exact Or.inr ⟨1, by omega⟩
  have hy2 : 2 ≤ y := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hne : x ≠ y := by
    rintro rfl
    have h_int : ((2 * (x : ℤ) - 1) ^ 2 : ℤ) = (x : ℤ) * (x : ℤ) * (k : ℤ) := by
      have hsub : x + x - 1 = 2 * x - 1 := by omega
      rw [hsub] at hk
      have hk_z : (((2 * x - 1 : ℕ) : ℤ) ^ 2) = ((x * x * k : ℕ) : ℤ) := by exact_mod_cast hk
      have hcast : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega
      simpa [hcast, mul_assoc] using hk_z
    have hd1 : (x : ℤ) ∣ 1 := ⟨(x : ℤ) * (k : ℤ) + 4 - 4 * (x : ℤ), by linear_combination h_int⟩
    have hle1 : (x : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    omega
  have hlt : y < x := lt_of_le_of_ne hyx hne.symm
  have hk_z : ((x : ℤ) + (y : ℤ) - 1) ^ 2 = (x : ℤ) * (y : ℤ) * (k : ℤ) := by
    have hcast : ((x + y - 1 : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) - 1 := by omega
    have hk_nat : (((x + y - 1 : ℕ) : ℤ) ^ 2) = ((x * y * k : ℕ) : ℤ) := by exact_mod_cast hk
    simpa [hcast, mul_assoc] using hk_nat
  let X' : ℤ := (k : ℤ) * (y : ℤ) + 2 - 2 * (y : ℤ) - (x : ℤ)
  have hprod_z : (x : ℤ) * X' = ((y : ℤ) - 1) ^ 2 := by
    dsimp only [X']
    linear_combination -hk_z
  have hpos_rhs : (0 : ℤ) < ((y : ℤ) - 1) ^ 2 := by
    have : (0 : ℤ) < (y : ℤ) - 1 := by omega
    positivity
  have hX'_pos : 0 < X' := by
    by_contra hnp
    have hle0 : X' ≤ 0 := le_of_not_gt hnp
    have hx_pos : (0 : ℤ) < (x : ℤ) := by omega
    have hmul_le : (x : ℤ) * X' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx_pos.le hle0
    linarith
  let x' : ℕ := X'.toNat
  have hx'_cast : (x' : ℤ) = X' := Int.toNat_of_nonneg hX'_pos.le
  have hx'1 : 1 ≤ x' := by omega
  have hprod_nat : x * x' = (y - 1) * (y - 1) := by
    have hz : ((x * x' : ℕ) : ℤ) = (((y - 1) * (y - 1) : ℕ) : ℤ) := by
      have hy_cast : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
      push_cast [hy_cast]
      rw [hx'_cast, hprod_z]
      ring
    exact_mod_cast hz
  have hx'_lt_y : x' < y := by
    have hym1_lt_x : y - 1 < x := by omega
    nlinarith
  have hvieta_z : ((x' : ℤ) + (y : ℤ) - 1) ^ 2 = (x' : ℤ) * (y : ℤ) * (k : ℤ) := by
    rw [hx'_cast]
    dsimp only [X']
    linear_combination hk_z
  have hdvd' : x' * y ∣ (x' + y - 1) ^ 2 := by
    refine ⟨k, ?_⟩
    have hz : (((x' + y - 1 : ℕ) : ℤ) ^ 2) = ((x' * y * k : ℕ) : ℤ) := by
      have hcast : ((x' + y - 1 : ℕ) : ℤ) = (x' : ℤ) + (y : ℤ) - 1 := by omega
      simpa [hcast, mul_assoc] using hvieta_z
    exact_mod_cast hz
  rcases ih x' y (by omega) hx'1 hy hdvd' with ⟨w, hw⟩ | hy_sq
  · left
    have hw_pos : 0 < w := by
      by_contra hw0
      have : w = 0 := by omega
      subst this
      omega
    have hww : x * (w * w) = (y - 1) * (y - 1) := by
      rw [sq] at hw
      rwa [← hw]
    have hd_wm : w ∣ y - 1 := sq_dvd_vieta hw_pos ⟨x, by linarith⟩
    obtain ⟨u, hu⟩ := hd_wm
    refine ⟨u, ?_⟩
    have heq : x * (w * w) = (u ^ 2) * (w * w) := by
      rw [hww, hu]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hw_pos hw_pos) heq
  · exact Or.inr hy_sq

private theorem vieta_main : ∀ s : ℕ, ∀ x y : ℕ, x + y = s → 1 ≤ x → 1 ≤ y →
    x * y ∣ (x + y - 1) ^ 2 → (∃ u : ℕ, x = u ^ 2) ∨ (∃ v : ℕ, y = v ^ 2) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y hsum hx hy hdvd
    rcases le_total y x with hyx | hxy
    · exact vieta_step_vieta hx hy hyx hdvd (fun x' y' hlt => ih (x' + y') (hsum ▸ hlt) x' y' rfl)
    · have hswap : y * x ∣ (y + x - 1) ^ 2 := by
        rwa [mul_comm, add_comm]
      exact (vieta_step_vieta hy hx hxy hswap
        (fun x' y' hlt => ih (x' + y') (by omega) x' y' rfl)).symm

private theorem half_square_vieta {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hdvd : (a+1)*(b+1) ∣ (a+b)^2) :
    (∃ u : ℕ, a+1 = 2*u^2) ∨ (∃ v : ℕ, b+1 = 2*v^2) := by
  obtain ⟨x₀, hax⟩ := ha
  obtain ⟨y₀, hby⟩ := hb
  let x := x₀ + 1
  let y := y₀ + 1
  have ha1 : a + 1 = 2 * x := by omega
  have hb1 : b + 1 = 2 * y := by omega
  have hab : (a + b) ^ 2 = 4 * (x + y - 1) ^ 2 := by
    have h1 : a + b = 2 * (x + y - 1) := by omega
    rw [h1]
    ring
  have hprod : (a + 1) * (b + 1) = 4 * (x * y) := by
    rw [ha1, hb1]
    ring
  rw [hprod, hab] at hdvd
  have hdvd' : x * y ∣ (x + y - 1) ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
  rcases vieta_main (x + y) x y rfl (by omega) (by omega) hdvd' with
    ⟨u, hu⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨u, by rw [ha1, hu]⟩
  · exact Or.inr ⟨v, by rw [hb1, hv]⟩

/-- Both small components are half-squares. -/
def H1 : Prop :=
  ∀ a c m p q r s : ℕ, 33 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q →
    a+1 = 2*r^2 → c+1 = 2*s^2 → p = q

/-- Both product components are half-squares. -/
def H2 : Prop :=
  ∀ a c m p q r s : ℕ, 33 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q →
    m*c+1 = 2*r^2 → m*a+1 = 2*s^2 → p = q

/-- The two mixed half-square cases. -/
def H3 : Prop :=
  ∀ a c m p q r s : ℕ, 33 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q →
    ((a+1 = 2*r^2 ∧ m*a+1 = 2*s^2) ∨ (m*c+1 = 2*r^2 ∧ c+1 = 2*s^2)) → p = q

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro hsmall hprod hmixed a c m p q hm ho hcop hac hca ha hc hf hg hq
  have hapos : 0 < a := by omega
  have hcpos : 0 < c := by omega
  have hmpos : 0 < m := by omega
  have ha_mc : a ≤ m*c := by
    have hc_mc : c ≤ m*c := by
      nth_rewrite 1 [← one_mul c]
      exact Nat.mul_le_mul_right c (by omega)
    exact hac.trans hc_mc
  have hdvd₁ : (a+1)*(m*c+1) ∣ (a+m*c)^2 := ⟨p, by simpa [mul_comm] using hf⟩
  have hdvd₂ : (c+1)*(m*a+1) ∣ (c+m*a)^2 := ⟨q, by simpa [mul_comm] using hg⟩
  have hodd₁ := odd_components_vieta hapos ha_mc hdvd₁
  have hodd₂ := odd_components_vieta hcpos hca hdvd₂
  have hsq₁ := half_square_vieta hodd₁.1 hodd₁.2 hdvd₁
  have hsq₂ := half_square_vieta hodd₂.1 hodd₂.2 hdvd₂
  rcases hsq₁ with ⟨r, hra⟩ | ⟨r, hrc⟩
  · rcases hsq₂ with ⟨s, hsc⟩ | ⟨s, hsa⟩
    · exact hsmall a c m p q r s hm ho hcop hac hca ha hc hf hg hq hra hsc
    · exact hmixed a c m p q r s hm ho hcop hac hca ha hc hf hg hq (Or.inl ⟨hra, hsa⟩)
  · rcases hsq₂ with ⟨s, hsc⟩ | ⟨s, hsa⟩
    · exact hmixed a c m p q r s hm ho hcop hac hca ha hc hf hg hq (Or.inr ⟨hrc, hsc⟩)
    · exact hprod a c m p q r s hm ho hcop hac hca ha hc hf hg hq hrc hsa

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1_H4_R1
