theorem main : Isle.Stmt.L_d5bef3532ad9 := by
  have h := Isle.Lib.L_092366c227a0
  unfold Isle.Stmt.L_092366c227a0 at h
  unfold Isle.Stmt.L_d5bef3532ad9
  obtain ⟨w, hcomp, hb0, hb1, hb2⟩ := h
  exact ⟨w, hcomp, by omega, by omega, by omega⟩
