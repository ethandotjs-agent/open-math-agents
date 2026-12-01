import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1
import Mathlib

theorem e396H1 : ∀ k n p : ℕ, p.Prime → k + 1 ≤ n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1 := by
  intro k n p hp hkn _ hdvd
  have hfact : Fact p.Prime := ⟨hp⟩
  set M : ℤ := ((p ^ (k + 1) : ℕ) : ℤ) with hM
  have hn : (n : ℤ) ≡ -1 [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    have : (M : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by rw [hM]; exact_mod_cast hdvd
    have e : (-1 : ℤ) - n = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact (dvd_neg).mpr this
  have key : ∀ j, j ≤ n → ((n.descFactorial j : ℕ) : ℤ) ≡ (-1) ^ j * (j.factorial : ℤ) [ZMOD M] := by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      rw [Nat.descFactorial_succ, Nat.factorial_succ]
      have h1 : ((n - j : ℕ) : ℤ) ≡ -((j : ℤ) + 1) [ZMOD M] := by
        rw [Nat.cast_sub (by omega)]
        calc (n : ℤ) - j ≡ -1 - j [ZMOD M] := hn.sub_right (j : ℤ)
          _ = -((j : ℤ) + 1) := by ring
      have h2 := h1.mul (ih (by omega))
      push_cast
      calc ((n - j : ℕ) : ℤ) * (n.descFactorial j : ℤ)
          ≡ -((j : ℤ) + 1) * ((-1) ^ j * (j.factorial : ℤ)) [ZMOD M] := h2
        _ = (-1) ^ (j + 1) * (((j : ℤ) + 1) * (j.factorial : ℤ)) := by ring
  set F := (k + 1).factorial with hF
  set X := n.descFactorial (k + 1) with hX
  have hXF : X = F * n.choose (k + 1) := Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
  have hF0 : F ≠ 0 := Nat.factorial_ne_zero _
  have hC0 : n.choose (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hX0 : X ≠ 0 := by rw [hXF]; exact mul_ne_zero hF0 hC0
  rw [← Finsupp.add_apply, ← Nat.factorization_mul hF0 hC0, ← hXF, Nat.factorization_def _ hp]
  set v := padicValNat p F with hv
  have hvlt : v < k + 1 := padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hcong := key (k + 1) hkn
  -- (M : ℤ) ∣ X - s * F
  have hdiff : (M : ℤ) ∣ (X : ℤ) - (-1) ^ (k + 1) * (F : ℤ) := (Int.ModEq.dvd hcong.symm)
  have hpv_F : p ^ v ∣ F := pow_padicValNat_dvd
  have hpv_M : ((p ^ v : ℕ) : ℤ) ∣ M := by
    rw [hM]; exact_mod_cast pow_dvd_pow p hvlt.le
  have hXv : p ^ v ∣ X := by
    have h1 : ((p ^ v : ℕ) : ℤ) ∣ (X : ℤ) - (-1) ^ (k + 1) * (F : ℤ) := hpv_M.trans hdiff
    have h2 : ((p ^ v : ℕ) : ℤ) ∣ (-1) ^ (k + 1) * (F : ℤ) :=
      Dvd.dvd.mul_left (by exact_mod_cast hpv_F) _
    have h3 := dvd_add h1 h2
    simp only [sub_add_cancel] at h3
    exact_mod_cast h3
  have hXv1 : ¬ p ^ (v + 1) ∣ X := by
    intro h
    have hM1 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ M := by
      rw [hM]; exact_mod_cast pow_dvd_pow p hvlt
    have h1 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (X : ℤ) - (-1) ^ (k + 1) * (F : ℤ) := hM1.trans hdiff
    have h2 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (X : ℤ) := by exact_mod_cast h
    have h3 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (-1) ^ (k + 1) * (F : ℤ) := by
      have := dvd_sub h2 h1
      simpa using this
    have h4 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (F : ℤ) := by
      rcases neg_one_pow_eq_or ℤ (k + 1) with h | h <;> rw [h] at h3
      · simpa using h3
      · simpa using h3
    have h5 : p ^ (v + 1) ∣ F := by exact_mod_cast h4
    exact pow_succ_padicValNat_not_dvd hF0 h5
  have heq : padicValNat p X = v := by
    apply le_antisymm
    · by_contra hc
      push Not at hc
      exact hXv1 ((pow_dvd_pow p hc).trans pow_padicValNat_dvd)
    · exact (padicValNat_dvd_iff_le hX0).mp hXv
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1.H1 := e396H1
