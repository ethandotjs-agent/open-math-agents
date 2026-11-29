import OMAReductions.R_OeisA232194_conjecture_1_R1

-- Step OeisA232194.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA232194.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A232194.key (n x : ℕ) (h1 : 1 ≤ x := by norm_num) (h2 : x < n := by norm_num) (hp : (n * x + (n - x)).Prime := by norm_num)
    (hq : (n * (n - x) - x).Prime := by norm_num) : OeisA232194.a n > 0 := by
  unfold OeisA232194.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, Finset.mem_Ico.2 ⟨h1, h2⟩, by dsimp only; rw [if_pos ⟨hp, hq⟩]; norm_num⟩

theorem OMA.solution : OMA.R_OeisA232194_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A232194.key 3 1
  · exact OMA.A232194.key 4 1
  · exact OMA.A232194.key 5 2
  · exact OMA.A232194.key 6 1
  · exact OMA.A232194.key 7 1
  · exact OMA.A232194.key 8 3
  · exact OMA.A232194.key 9 1
  · exact OMA.A232194.key 10 1
  · exact OMA.A232194.key 11 2
  · exact OMA.A232194.key 12 1
  · exact OMA.A232194.key 13 4
  · exact OMA.A232194.key 14 3
  · exact OMA.A232194.key 15 2
  · exact OMA.A232194.key 16 1
  · exact OMA.A232194.key 17 5
  · exact OMA.A232194.key 18 5
  · exact OMA.A232194.key 19 6
  · exact OMA.A232194.key 20 9
  · exact OMA.A232194.key 21 1
  · exact OMA.A232194.key 22 1
  · exact OMA.A232194.key 23 3
  · exact OMA.A232194.key 24 19
  · exact OMA.A232194.key 25 3
  · exact OMA.A232194.key 26 5
  · exact OMA.A232194.key 27 1
  · exact OMA.A232194.key 28 9
  · exact OMA.A232194.key 29 3
  · exact OMA.A232194.key 30 7
  · exact OMA.A232194.key 31 1
  · exact OMA.A232194.key 32 9
  · exact OMA.A232194.key 33 2
  · exact OMA.A232194.key 34 13
  · exact OMA.A232194.key 35 2
  · exact OMA.A232194.key 36 1
  · exact OMA.A232194.key 37 4
  · exact OMA.A232194.key 38 3
  · exact OMA.A232194.key 39 4
  · exact OMA.A232194.key 40 1
  · exact OMA.A232194.key 41 5
  · exact OMA.A232194.key 42 1
  · exact OMA.A232194.key 43 9
  · exact OMA.A232194.key 44 3
  · exact OMA.A232194.key 45 1
  · exact OMA.A232194.key 46 21
  · exact OMA.A232194.key 47 2
  · exact OMA.A232194.key 48 13
  · exact OMA.A232194.key 49 1
  · exact OMA.A232194.key 50 3
  · exact OMA.A232194.key 51 1
  · exact OMA.A232194.key 52 7
  · exact OMA.A232194.key 53 5
  · exact OMA.A232194.key 54 1
  · exact OMA.A232194.key 55 1
  · exact OMA.A232194.key 56 5
  · exact OMA.A232194.key 57 1
  · exact OMA.A232194.key 58 3
  · exact OMA.A232194.key 59 3
  · exact OMA.A232194.key 60 19
  · exact OMA.A232194.key 61 9
  · exact OMA.A232194.key 62 5
  · exact OMA.A232194.key 63 10
  · exact OMA.A232194.key 64 9
  · exact OMA.A232194.key 65 2
  · exact OMA.A232194.key 66 1
  · exact OMA.A232194.key 67 4
  · exact OMA.A232194.key 68 23
  · exact OMA.A232194.key 69 1
  · exact OMA.A232194.key 70 9
  · exact OMA.A232194.key 71 12
  · exact OMA.A232194.key 72 7
  · exact OMA.A232194.key 73 12
  · exact OMA.A232194.key 74 5
  · exact OMA.A232194.key 75 16
  · exact OMA.A232194.key 76 7
  · exact OMA.A232194.key 77 9
  · exact OMA.A232194.key 78 5
  · exact OMA.A232194.key 79 10
  · exact OMA.A232194.key 80 17
  · exact OMA.A232194.key 81 2
  · exact OMA.A232194.key 82 15
  · exact OMA.A232194.key 83 8
  · exact OMA.A232194.key 84 1
  · exact OMA.A232194.key 85 3
  · exact OMA.A232194.key 86 15
  · exact OMA.A232194.key 87 1
  · exact OMA.A232194.key 88 3
  · exact OMA.A232194.key 89 14
  · exact OMA.A232194.key 90 1
  · exact OMA.A232194.key 91 12
  · exact OMA.A232194.key 92 27
  · exact OMA.A232194.key 93 2
  · exact OMA.A232194.key 94 15
  · exact OMA.A232194.key 95 9
  · exact OMA.A232194.key 96 5
  · exact OMA.A232194.key 97 1
  · exact OMA.A232194.key 98 9
  · exact OMA.A232194.key 99 8
  · exact OMA.A232194.key 100 3
  · exact OMA.A232194.key 101 17
  · exact OMA.A232194.key 102 77
  · exact OMA.A232194.key 103 13
  · exact OMA.A232194.key 104 9
  · exact OMA.A232194.key 105 4
  · exact OMA.A232194.key 106 9
  · exact OMA.A232194.key 107 9
  · exact OMA.A232194.key 108 5
  · exact OMA.A232194.key 109 3
  · exact OMA.A232194.key 110 21
  · exact OMA.A232194.key 111 2
  · exact OMA.A232194.key 112 25
  · exact OMA.A232194.key 113 2
  · exact OMA.A232194.key 114 29
  · exact OMA.A232194.key 115 1
  · exact OMA.A232194.key 116 51
  · exact OMA.A232194.key 117 14
  · exact OMA.A232194.key 118 9
  · exact OMA.A232194.key 119 6
  · exact OMA.A232194.key 120 7
