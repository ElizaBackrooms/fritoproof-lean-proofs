theorem main : Isle.Stmt.L_b88495059808 → Isle.Stmt.L_05269ec84b92 → Isle.Stmt.L_997f72bfa032 → Isle.Stmt.L_1132b33b9c5a → Isle.Stmt.L_788df6dec522 → Isle.Stmt.L_68625b2f1822 → Isle.Stmt.L_720bcc1fd9e7 := by
  intro h1 h2 h3 h4 h5 h6
  unfold Isle.Stmt.L_720bcc1fd9e7
  intro x hx1 hx2 l hl
  by_cases h : x < 3029
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 3242
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 3456
      · exact h3 x (by omega) h l hl
      ·
        by_cases h : x < 3669
        · exact h4 x (by omega) h l hl
        ·
          by_cases h : x < 3882
          · exact h5 x (by omega) h l hl
          ·
            exact h6 x (by omega) (by omega) l hl
