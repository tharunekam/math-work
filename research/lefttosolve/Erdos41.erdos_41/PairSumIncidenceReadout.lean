module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.PairSumIncidenceReadout

private theorem supported {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x, x ∈ [a,b,c] → P x := by
  intro x h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl <;> assumption

private theorem membership {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d e f : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) (eq : a+b+c=d+e+f) :
    (c=d ∨ c=e ∨ c=f) ∧ (f=a ∨ f=b ∨ f=c) := by
  have p := hP [a,b,c] [d,e,f] (supported ha hb hc) (supported hd he hf) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have left := p.mem_iff.mp (show c∈[a,b,c] from .tail _ (.tail _ (.head _)))
  have right := p.mem_iff.mpr (show f∈[d,e,f] from .tail _ (.tail _ (.head _)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
  exact ⟨left,right⟩

/-- An occurrence of an old shift in differences of selected pair sums
must use a common neighbor of the uniquely specified old endpoints. -/
theorem native {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (E : Nat → Nat → Prop) (symm : ∀ {x y}, E x y → E y x)
    {a b c d p q : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hp : P p) (hq : P q) (neq : p≠q) (e1 : E a b) (e2 : E c d)
    (eq : a+b+q=c+d+p) :
    ∃ z, E p z ∧ E q z ∧ a+b=p+z ∧ c+d=q+z := by
  obtain ⟨qmem,pmem⟩ := membership hP ha hb hq hc hd hp eq
  rcases pmem with pa|pb|bad
  · subst a
    rcases qmem with qc|qd|bad
    · subst c
      have same : b=d := by omega
      subst d
      exact ⟨b,e1,e2,rfl,rfl⟩
    · subst d
      have same : b=c := by omega
      subst c
      exact ⟨b,e1,symm e2,rfl,by omega⟩
    · omega
  · subst b
    rcases qmem with qc|qd|bad
    · subst c
      have same : a=d := by omega
      subst d
      exact ⟨a,symm e1,e2,by omega,rfl⟩
    · subst d
      have same : a=c := by omega
      subst c
      exact ⟨a,symm e1,symm e2,by omega,by omega⟩
    · omega
  · omega

/-- A unique common neighbor makes both pair labels unique, even when
the ambient row is infinite. -/
theorem labels_unique {E : Nat → Nat → Prop} {p q v w v' w' : Nat}
    (cross : ∀ z z', E p z → E q z → E p z' → E q z' → z=z')
    (one : ∃ z, E p z ∧ E q z ∧ v=p+z ∧ w=q+z)
    (two : ∃ z, E p z ∧ E q z ∧ v'=p+z ∧ w'=q+z) : v=v' ∧ w=w' := by
  obtain ⟨z,hp,hq,_,_⟩ := one
  obtain ⟨z',hp',hq',_,_⟩ := two
  have h := cross z z' hp hq hp' hq'
  omega

/-- At a proper target, specifying a site of one sign pins the other
three sites with the opposite pair listed in increasing order. -/
theorem fixed_slot {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {b c d B C D : Nat} (hb : P b) (hc : P c) (hd : P d)
    (hB : P B) (hC : P C) (hD : P D) (bc : b≠c) (bd : b≠d)
    (ord : c<d) (ord' : C<D) (eq : c+d+B=C+D+b) :
    b=B ∧ c=C ∧ d=D := by
  have pin := (membership hP hc hd hB hC hD hb eq).2
  have eb : b=B := by omega
  have p := hP [b,c,d] [b,C,D] (supported hb hc hd) (supported hb hC hD) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have c1 := p.cons_inv.mem_iff.mp (show c∈[c,d] from .head _)
  have d1 := p.cons_inv.mem_iff.mp (show d∈[c,d] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c1 d1
  omega

end Erdos41.PairSumIncidenceReadout
