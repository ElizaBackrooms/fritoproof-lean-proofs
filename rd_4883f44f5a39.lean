theorem main : Isle.Stmt.L_1bacf1511f7f → Isle.Stmt.L_c24423a730a2 → Isle.Stmt.L_14b302266e36 → Isle.Stmt.L_b46994dda555 := by
  intro h1 h2 h3
  unfold Isle.Stmt.L_b46994dda555
  intro x hx1 hx2 l hl
  by_cases h : x < 59
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 94
    · exact h2 x (by omega) h l hl
    ·
      exact h3 x (by omega) (by omega) l hl
