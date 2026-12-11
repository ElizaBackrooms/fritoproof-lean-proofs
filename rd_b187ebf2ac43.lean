theorem main : Isle.Stmt.L_4a2c94b32c3b → Isle.Stmt.L_a76dde46f432 → Isle.Stmt.L_ea91878adcee → Isle.Stmt.L_f1f77077ab70 → Isle.Stmt.L_b3ac5c137121 → Isle.Stmt.L_bc2019ec8731 → Isle.Stmt.L_68625b2f1822 → Isle.Stmt.L_c2426216ff06 := by
  intro h1 h2 h3 h4 h5 h6 h7
  unfold Isle.Stmt.L_c2426216ff06
  intro x hx1 hx2 l hl
  by_cases h : x < 3527
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 3598
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 3669
      · exact h3 x (by omega) h l hl
      ·
        by_cases h : x < 3740
        · exact h4 x (by omega) h l hl
        ·
          by_cases h : x < 3811
          · exact h5 x (by omega) h l hl
          ·
            by_cases h : x < 3882
            · exact h6 x (by omega) h l hl
            ·
              exact h7 x (by omega) (by omega) l hl
