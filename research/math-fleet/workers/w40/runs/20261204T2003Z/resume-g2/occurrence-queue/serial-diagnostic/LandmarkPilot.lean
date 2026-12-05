import DenseCommon
private def w40DiagnosticMark (line : Nat) : IO Unit := do
  IO.FS.withFile "W40-landmarks.tsv" .append fun handle => do
    let now ← IO.monoMsNow
    handle.putStrLn (toString line ++ "\t" ++ toString now)
    handle.flush
#eval w40DiagnosticMark 1
namespace W40FullPairs
private theorem take_cons {p : Nat → Bool} {x : Nat} {xs : List Nat} (h : p x = true) (t : xs.all p = true) : (x::xs).all p = true := by simp only [List.all_cons,h,t,Bool.and_self]
theorem combine24 {j : Nat}
  (h0 : single (24*j+0) = true)
  (h1 : single (24*j+1) = true)
  (h2 : single (24*j+2) = true)
  (h3 : single (24*j+3) = true)
  (h4 : single (24*j+4) = true)
  (h5 : single (24*j+5) = true)
  (h6 : single (24*j+6) = true)
  (h7 : single (24*j+7) = true)
  (h8 : single (24*j+8) = true)
  (h9 : single (24*j+9) = true)
  (h10 : single (24*j+10) = true)
  (h11 : single (24*j+11) = true)
  (h12 : single (24*j+12) = true)
  (h13 : single (24*j+13) = true)
  (h14 : single (24*j+14) = true)
  (h15 : single (24*j+15) = true)
  (h16 : single (24*j+16) = true)
  (h17 : single (24*j+17) = true)
  (h18 : single (24*j+18) = true)
  (h19 : single (24*j+19) = true)
  (h20 : single (24*j+20) = true)
  (h21 : single (24*j+21) = true)
  (h22 : single (24*j+22) = true)
  (h23 : single (24*j+23) = true) : block j = true :=
  (take_cons h0 (take_cons h1 (take_cons h2 (take_cons h3 (take_cons h4 (take_cons h5 (take_cons h6 (take_cons h7 (take_cons h8 (take_cons h9 (take_cons h10 (take_cons h11 (take_cons h12 (take_cons h13 (take_cons h14 (take_cons h15 (take_cons h16 (take_cons h17 (take_cons h18 (take_cons h19 (take_cons h20 (take_cons h21 (take_cons h22 (take_cons h23 rfl))))))))))))))))))))))))
end W40FullPairs
namespace W40FullPairs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def pass10 : PLift (block 10 = true) := ⟨by apply combine24 <;> decide +kernel⟩
#eval w40DiagnosticMark 34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def pass79 : PLift (block 79 = true) := ⟨by apply combine24 <;> decide +kernel⟩
#eval w40DiagnosticMark 37
theorem both : block 10 = true ∧ block 79 = true := ⟨pass10.down,pass79.down⟩
#print axioms both
#eval w40DiagnosticMark 39
end W40FullPairs
