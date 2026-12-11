theorem main : Isle.Stmt.L_2e2821779d3c → Isle.Stmt.L_d4dabc19b784 → Isle.Stmt.L_17bb3e0e9566 := by
  intro h1 h2
  unfold Isle.Stmt.L_17bb3e0e9566
  intro x hx1 hx2 l hl
  by_cases h : x < 3918
  · exact h1 x (by omega) h l hl
  ·
    exact h2 x (by omega) (by omega) l hl
