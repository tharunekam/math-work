prelude
import Init.Omega

namespace A154258.GapTransport

/-- The two inequalities express distance at most d without truncated subtraction. -/
def Near (d x y : Nat) : Prop := x ≤ y+d ∧ y ≤ x+d

def Tracks (p q : Nat → Prop) (d : Nat) : Prop :=
  ∀ x, p x → ∃ y, q y ∧ Near d x y

def Gap (p : Nat → Prop) (a b : Nat) : Prop :=
  p a ∧ p b ∧ a < b ∧ ∀ z, p z → z ≤ a ∨ b ≤ z

private theorem last_member (p : Nat → Prop) (n : Nat) (h : ∃ x, x≤n ∧ p x) :
    ∃ u, p u ∧ u≤n ∧ ∀ x, p x → x≤n → x≤u := by
  induction n with
  | zero =>
    obtain ⟨x,hx,hp⟩ := h
    have e : x=0 := by omega
    exact ⟨0,e ▸ hp,Nat.le_refl _,fun _ _ h' => h'⟩
  | succ n ih =>
    by_cases hs : p (n+1)
    · exact ⟨n+1,hs,Nat.le_refl _,fun _ _ h' => h'⟩
    · obtain ⟨w,hw,pw⟩ := h
      have ne : w ≠ n+1 := fun e => hs (e ▸ pw)
      obtain ⟨u,pu,hu,maximal⟩ := ih ⟨w,by omega,pw⟩
      refine ⟨u,pu,by omega,?_⟩
      intro x px hx
      have ne' : x≠n+1 := fun e => hs (e ▸ px)
      exact maximal x px (by omega)

private theorem first_member (p : Nat → Prop) (n : Nat) (h : ∃ x, x≤n ∧ p x) :
    ∃ v, p v ∧ ∀ x, p x → v≤x := by
  induction n with
  | zero =>
    obtain ⟨x,hx,hp⟩ := h
    have e : x=0 := by omega
    exact ⟨0,e ▸ hp,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases hs : ∃ x, x≤n ∧ p x
    · exact ih hs
    · obtain ⟨w,hw,pw⟩ := h
      refine ⟨w,pw,?_⟩
      intro x px
      by_cases hx : w≤x
      · exact hx
      · exact False.elim (hs ⟨x,by omega,px⟩)

/-- Each sufficiently wide discrete gap yields a gap of the other set with both
endpoints at distance at most d. Both directions of approximation are needed. -/
theorem transport {p q : Nat → Prop} {a b d : Nat} (pq : Tracks p q d)
    (qp : Tracks q p d) (h : Gap p a b) (wide : a+2*d < b) :
    ∃ u v, Gap q u v ∧ Near d a u ∧ Near d b v := by
  obtain ⟨pa,pb,_,avoid⟩ := h
  obtain ⟨l,ql,al,la⟩ := pq a pa
  obtain ⟨r,qr,br,rb⟩ := pq b pb
  obtain ⟨u,qu,ua,last⟩ := last_member q (a+d) ⟨l,la,ql⟩
  obtain ⟨v,⟨qv,bv⟩,first⟩ := first_member (fun w => q w ∧ b≤w+d) r
    ⟨r,Nat.le_refl _,qr,br⟩
  have lu := last l ql la
  have vr := first r ⟨qr,br⟩
  refine ⟨u,v,⟨qu,qv,by omega,?_⟩,⟨by omega,ua⟩,⟨bv,by omega⟩⟩
  intro z qz
  obtain ⟨w,pw,zw,wz⟩ := qp z qz
  rcases avoid w pw with wl | wr
  · exact Or.inl (last z qz (by omega))
  · exact Or.inr (first z ⟨qz,by omega⟩)

/-- The transferred gap is unique when each endpoint moves by at most d. -/
theorem unique {q : Nat → Prop} {a b u v x y d : Nat}
    (g₁ : Gap q u v) (g₂ : Gap q x y) (au : Near d a u) (bv : Near d b v)
    (ax : Near d a x) (by' : Near d b y) (wide : a+2*d < b) : u=x ∧ v=y := by
  obtain ⟨qu,qv,_,avoid₁⟩ := g₁
  obtain ⟨qx,qy,_,avoid₂⟩ := g₂
  obtain ⟨_,ua⟩ := au
  obtain ⟨bz,_⟩ := bv
  obtain ⟨_,xa⟩ := ax
  obtain ⟨bt,_⟩ := by'
  have h₁ := avoid₁ x qx
  have h₂ := avoid₂ u qu
  have h₃ := avoid₁ y qy
  have h₄ := avoid₂ v qv
  omega

#print axioms transport
#print axioms unique
end A154258.GapTransport

