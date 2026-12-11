theorem main : Isle.Stmt.L_efaa3c1e5dca → Isle.Stmt.L_281ce4b8fafb → Isle.Stmt.L_e89350af8fc2 → Isle.Stmt.L_1fd8363b3a4c → Isle.Stmt.L_6e2ffe4ff18e → Isle.Stmt.L_0a90e937867c := by
  intro h1 h2 h3 h4 h5
  unfold Isle.Stmt.L_0a90e937867c
  intro x hx1 hx2 l hl
  by_cases h : x < 2240
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 2384
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 2528
      · exact h3 x (by omega) h l hl
      ·
        by_cases h : x < 2672
        · exact h4 x (by omega) h l hl
        ·
          exact h5 x (by omega) (by omega) l hl
