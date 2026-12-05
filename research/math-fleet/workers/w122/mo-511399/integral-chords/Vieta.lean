import Init
namespace SixInputs.Vieta

def Same (a b : Int) : Prop := ∃ m n : Int, 0<m ∧ 0<n ∧ a*m^2=b*n^2

theorem same_refl (a : Int) : Same a a := ⟨1,1,by decide,by decide,rfl⟩
theorem same_symm {a b : Int} (h:Same a b) : Same b a := by
  obtain ⟨m,n,hm,hn,e⟩:=h
  exact ⟨n,m,hn,hm,e.symm⟩
theorem same_trans {a b c : Int} (h:Same a b) (h':Same b c) : Same a c := by
  obtain ⟨m,n,hm,hn,e⟩:=h
  obtain ⟨p,q,hp,hq,e'⟩:=h'
  refine ⟨m*p,n*q,Int.mul_pos hm hp,Int.mul_pos hn hq,?_⟩
  calc
    a*(m*p)^2 = (a*m^2)*p^2 := by grind
    _ = (b*n^2)*p^2 := by rw [e]
    _ = (b*p^2)*n^2 := by grind
    _ = (c*q^2)*n^2 := by rw [e']
    _ = c*(n*q)^2 := by grind

def Pair (a b c : Int) : Prop := Same a b ∨ Same a c ∨ Same b c
def Invariant (a b c k : Int) : Prop :=
  (a+b+c)^2-4*(a*b+a*c+b*c)=k*a*b*c

theorem jump {a b c k : Int} (ha:0<a) (hab:a<b) (hbc:b≤c) (h:Invariant a b c k) :
    ∃ d : Int, 0<d ∧ d<b ∧ Invariant a b d k ∧ Same d c := by
  let d:=2*(a+b)+k*a*b-c
  have prod : c*d=(b-a)^2 := by dsimp [d]; unfold Invariant at h; grind
  have pos := Int.mul_pos (by omega : 0<b-a) (by omega : 0<b-a)
  have hd : 0<d := by
    apply Classical.byContradiction
    intro no
    have := Int.mul_nonneg (by omega : 0≤c) (by omega : 0≤ -d)
    grind
  have lt : d<b := by
    apply Classical.byContradiction
    intro no
    have h₁:=Int.mul_nonneg (by omega : 0≤c-b) (by omega : 0≤d)
    have h₂:=Int.mul_nonneg (by omega : 0≤b) (by omega : 0≤d-b)
    have h₃:=Int.mul_pos ha (by omega : 0<2*b-a)
    grind
  refine ⟨d,hd,lt,?_,?_⟩
  · unfold Invariant at *
    dsimp [d]
    grind
  · exact ⟨c,b-a,by omega,by omega,by
      calc d*c^2 = c*(c*d) := by grind
           _ = c*(b-a)^2 := by rw [prod]⟩

private theorem descend (N:Nat) : ∀ a b c k:Int, 0<a → a≤b → b≤c →
    Invariant a b c k → (a+b+c).toNat≤N → Pair a b c := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b c k ha hab hbc h hN
    by_cases eq:a=b
    · subst b
      exact Or.inl (same_refl a)
    obtain ⟨d,hd,lt,inv,sc⟩:=jump ha (by omega : a<b) hbc h
    have M : (a+b+d).toNat<N := by omega
    have res : Pair a b d := by
      by_cases left:d≤a
      · have hh : Invariant d a b k := by unfold Invariant at *; grind
        have p:=ih (a+b+d).toNat M d a b k hd left hab hh (by omega)
        rcases p with p|p|p
        · exact Or.inr (Or.inl (same_symm p))
        · exact Or.inr (Or.inr (same_symm p))
        · exact Or.inl p
      · have hh : Invariant a d b k := by unfold Invariant at *; grind
        have p:=ih (a+b+d).toNat M a d b k ha (by omega) (by omega) hh (by omega)
        rcases p with p|p|p
        · exact Or.inr (Or.inl p)
        · exact Or.inl p
        · exact Or.inr (Or.inr (same_symm p))
    rcases res with p|p|p
    · exact Or.inl p
    · exact Or.inr (Or.inl (same_trans p sc))
    · exact Or.inr (Or.inr (same_trans p sc))

theorem coefficient_square_class {a b c k:Int} (ha:0<a) (hab:a≤b) (hbc:b≤c)
    (h:Invariant a b c k) : Pair a b c :=
  descend (a+b+c).toNat a b c k ha hab hbc h (by omega)
#print axioms coefficient_square_class
end SixInputs.Vieta
