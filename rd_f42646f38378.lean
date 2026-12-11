theorem main : Isle.Stmt.L_931200dcfe24 → Isle.Stmt.L_38275e10e9a6 → Isle.Stmt.L_25c03abe9d75 → Isle.Stmt.L_977635fe43fd → Isle.Stmt.L_7f283b997551 → Isle.Stmt.L_4d70fceefe76 → Isle.Stmt.L_039ccc6cf866 → Isle.Stmt.L_e89350af8fc2 := by
  intro h1 h2 h3 h4 h5 h6 h7
  unfold Isle.Stmt.L_e89350af8fc2
  intro x hx1 hx2 l hl
  by_cases h : x < 2400
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 2416
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 2432
      · exact h3 x (by omega) h l hl
      ·
        by_cases h : x < 2480
        · exact h4 x (by omega) h l hl
        ·
          by_cases h : x < 2496
          · exact h5 x (by omega) h l hl
          ·
            by_cases h : x < 2512
            · exact h6 x (by omega) h l hl
            ·
              exact h7 x (by omega) (by omega) l hl
