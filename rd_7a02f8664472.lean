-- proofminer contest5 reduction rd_7a02f8664472 on lm_8c4e967d3866, verified
theorem main : Isle.Stmt.L_d0314f4c78d1 → Isle.Stmt.L_0eeb57ba78ef → Isle.Stmt.L_a77aa6016443 → Isle.Stmt.L_8c4e967d3866 := by
  intro c1 c2 c3
  intro x h1 h2
  by_cases hc0 : x < 1780
  · exact c1 x (by omega) (by omega)
  by_cases hc1 : x < 1825
  · exact c2 x (by omega) (by omega)
  exact c3 x (by omega) (by omega)
