import OMAReductions.R_erdos_451_R1

theorem OMA.solution : OMA.R_erdos_451_R1.H1 := by
  intro k hk
  have hf := Nat.self_le_factorial (2 * k + 1)
  have hex : ∃ n, OMA.S_erdos_451.good k n := by
    refine ⟨(2 * k + 1).factorial, by omega, ?_⟩
    intro p hp hkp hp2 hdvd
    obtain ⟨i, hi, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_Icc] at hi
    have hpn : p ∣ (2 * k + 1).factorial := Nat.dvd_factorial hp.pos (by omega)
    have hpi : p ∣ i := by
      have hle : i ≤ (2 * k + 1).factorial := by omega
      have h := Nat.dvd_sub hpn hd
      rwa [Nat.sub_sub_self hle] at h
    have := Nat.le_of_dvd (by omega) hpi
    omega
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
