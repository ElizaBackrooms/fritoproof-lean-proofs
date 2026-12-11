theorem main : Isle.Stmt.L_b388764e4a96 → Isle.Stmt.L_72858543388e → Isle.Stmt.L_69fc4b5d83ea → Isle.Stmt.L_a30199ffacf8 := by
  intro h1 h2 h3
  unfold Isle.Stmt.L_a30199ffacf8
  intro x hx1 hx2 l hl
  by_cases h : x < 1632
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 1648
    · exact h2 x (by omega) h l hl
    ·
      exact h3 x (by omega) (by omega) l hl
