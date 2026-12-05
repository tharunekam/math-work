import BoundaryTypes
namespace W386Boundary

structure Checks : Prop where
  pair : ∀ a b, a < b → pairBad a b = 0
  three : ∀ a b, a < b → ∀ c, b < c → threeBad a b c = 0
  four : ∀ a b, a < b → ∀ c, b < c → ∀ d, c < d → fourBad a b c d = 0
  five : ∀ a b, a < b → ∀ c, b < c → ∀ d, c < d → ∀ e, d < e → fiveBad a b c d e = 0
  six : ∀ (i : Model) {a b c d e f : Point}, a < b → b < c → c < d → d < e → e < f →
    model i a b c = false → model i b c d = false → model i c d e = false → model i d e f = false → False

private theorem bitZero (i : Model) {w : Nat} (h : w = 0) : w.testBit i = false := by
  rw [h, Nat.zero_testBit]

theorem packet (checks : Checks) (i : Model) : Packet (model i) := by
  intro a b c d ab bc cd
  have h := checks.four a b ab c bc d cd
  simp only [fourBad,Nat.or_eq_zero_iff] at h
  have hp := bitZero i h.1.1
  simp only [packetBad,alternates,Nat.testBit_or,Nat.testBit_and,test_negWord] at hp
  unfold model
  cases hx : (yes a b c).testBit i <;> cases hy : (yes a b d).testBit i <;>
    cases hz : (yes a c d).testBit i <;> cases hw : (yes b c d).testBit i <;> simp_all

private theorem flags3 (checks : Checks) (i : Model) {a b c : Point} (ab : a<b) (bc : b<c)
    (t : model i a b c = true) : (pos3 a c).testBit i = true := by
  have h := bitZero i (checks.three a b ab c bc)
  change (yes a b c).testBit i = true at t
  simpa [threeBad,Nat.testBit_and,test_negWord,t] using h

private theorem flags4pos (checks : Checks) (i : Model) {a b c d : Point} (ab : a<b) (bc : b<c) (cd : c<d)
    (x : model i a b c = true) (y : model i b c d = true) : (pos4 a d).testBit i = true := by
  have h := checks.four a b ab c bc d cd
  simp only [fourBad,Nat.or_eq_zero_iff] at h
  have z := bitZero i h.1.2
  unfold model at x y
  simpa [Nat.testBit_and,test_negWord,x,y] using z

private theorem flags4neg (checks : Checks) (i : Model) {a b c d : Point} (ab : a<b) (bc : b<c) (cd : c<d)
    (x : model i a b c = false) (y : model i b c d = false) : (neg4 a d).testBit i = true := by
  have h := checks.four a b ab c bc d cd
  simp only [fourBad,Nat.or_eq_zero_iff] at h
  have z := bitZero i h.2
  unfold model at x y
  simpa [no,Nat.testBit_and,test_negWord,x,y] using z

private theorem flags5neg (checks : Checks) (i : Model) {a b c d e : Point}
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e)
    (x : model i a b c = false) (y : model i b c d = false) (z : model i c d e = false) :
    (neg5 a e).testBit i = true := by
  have h := checks.five a b ab c bc d cd e de
  simp only [fiveBad,Nat.or_eq_zero_iff] at h
  have r := bitZero i h.2
  unfold model at x y z
  simpa [no,Nat.testBit_and,test_negWord,x,y,z] using r

theorem avoids (checks : Checks) (i : Model) : ¬ Outcome (model i) := by
  intro result
  rcases result with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩ := h
    have f := checks.five a b ab c bc d cd e de
    simp only [fiveBad,Nat.or_eq_zero_iff] at f
    have r := bitZero i f.1
    unfold model at x y z
    simp [Nat.testBit_and,x,y,z] at r
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,x,y,z,w⟩ := h
    exact checks.six i ab bc cd de ef x y z w
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,px,py,nu,nv⟩ := h
    have p := flags4pos checks i ax xy yb px py
    have n := flags4neg checks i au uv vb nu nv
    have e := checks.pair a b (Nat.lt_trans ax (Nat.lt_trans xy yb))
    simp only [pairBad,Nat.or_eq_zero_iff] at e
    have r := bitZero i e.2
    simp [Nat.testBit_and,p,n] at r
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,px,nu,nv,nw⟩ := h
    have p := flags3 checks i ax xb px
    have n := flags5neg checks i au uv vw wb nu nv nw
    have e := checks.pair a b (Nat.lt_trans ax xb)
    simp only [pairBad,Nat.or_eq_zero_iff] at e
    have r := bitZero i e.1
    simp [Nat.testBit_and,p,n] at r

end W386Boundary
