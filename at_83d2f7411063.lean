theorem main : Isle.Stmt.L_c3016ce236b5 := by
  have h := Isle.Lib.L_3a425c92afbc
  unfold Isle.Stmt.L_3a425c92afbc at h
  unfold Isle.Stmt.L_c3016ce236b5
  obtain ⟨w, hcomp, hb0⟩ := h
  exact ⟨w, hcomp, by omega⟩
