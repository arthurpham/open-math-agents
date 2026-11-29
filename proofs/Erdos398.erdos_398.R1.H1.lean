import OMAReductions.R_Erdos398_erdos_398_R1

theorem OMA.solution : OMA.R_Erdos398_erdos_398_R1.H1 := fun n hn => by
  obtain ⟨v, hv⟩ := Nat.dvd_factorial (by decide : 0 < 4) hn
  rw [hv, Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.even_or_odd' m with ⟨x, rfl | rfl⟩
    · ring_nf at hm
      omega
    · exact ⟨x, by nlinarith⟩
  · rintro ⟨x, rfl⟩
    exact ⟨2 * x + 1, by ring⟩
