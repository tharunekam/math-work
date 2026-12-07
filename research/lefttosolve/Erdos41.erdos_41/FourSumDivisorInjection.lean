module
prelude
public import FourSumHadamard
public import ListTripleBridge
@[expose] public section

namespace Erdos41.FourSumDivisorInjection

structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int

def PairUnique (A : Int → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a ≤ b → c ≤ d →
    a+b=c+d → a=c ∧ b=d

/-- Transport an ordinary B₃ set of natural numbers to the integer pair-recovery premise. -/
theorem natural_pair_unique (A : Nat → Prop) (hA : ListTripleBridge.Unique A) :
    PairUnique (fun z => ∃ n : Nat, A n ∧ (n:Int)=z) := by
  rintro a b c d ⟨aa,ha,rfl⟩ ⟨bb,hb,rfl⟩ ⟨cc,hc,rfl⟩ ⟨dd,hd,rfl⟩ hab hcd he
  have p : ([aa,aa,bb] : List Nat).Perm [aa,cc,dd] := by
    apply hA
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · rfl
    · rfl
    · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  have q : ([aa,bb] : List Nat).Perm [cc,dd] := p.cons_inv
  have m1 := q.mem_iff.mp (show aa ∈ [aa,bb] from .head _)
  have m2 := q.mem_iff.mpr (show cc ∈ [cc,dd] from .head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
  omega

def Good (A : Int → Prop) (x : Quad) : Prop :=
  A x.a ∧ A x.b ∧ A x.c ∧ A x.d ∧ x.a≤x.b ∧ x.b≤x.c ∧ x.c≤x.d

def total (x : Quad) := x.a+x.b+x.c+x.d
def imbalance (x : Quad) := x.c+x.d-x.a-x.b
def skew (x : Quad) :=
  imbalance x * (x.b+x.d-x.a-x.c) * (x.a+x.d-x.b-x.c)

theorem canonical (x : Quad) : 3*skew x =
    8*(x.a^3+x.b^3+x.c^3+x.d^3)-
      6*total x*(x.a^2+x.b^2+x.c^2+x.d^2)+(total x)^3 := by
  have h := FourSumHadamard.factorization x.a x.b x.c x.d
  unfold skew imbalance total
  grind

theorem pair_recovery (A : Int → Prop) (hu : PairUnique A) (x y : Quad)
    (hx : Good A x) (hy : Good A y) (hs : total x=total y)
    (hi : imbalance x=imbalance y) : x=y := by
  rcases hx with ⟨xa,xb,xc,xd,xab,_,xcd⟩
  rcases hy with ⟨ya,yb,yc,yd,yab,_,ycd⟩
  unfold total at hs
  unfold imbalance at hi
  obtain ⟨ha,hb⟩ := hu _ _ _ _ xa xb ya yb xab yab (by omega)
  obtain ⟨hc,hd⟩ := hu _ _ _ _ xc xd yc yd xcd ycd (by omega)
  cases x; cases y; simp_all

theorem zero_shape (A : Int → Prop) (hu : PairUnique A) (x : Quad)
    (hx : Good A x) (h : skew x=0) : x.a=x.b ∧ x.c=x.d := by
  rcases hx with ⟨xa,xb,xc,xd,xab,xbc,xcd⟩
  unfold skew imbalance at h
  rcases Int.mul_eq_zero.mp h with hp|hp
  · rcases Int.mul_eq_zero.mp hp with hp|hp <;> omega
  · obtain ⟨hab,hdc⟩ := hu _ _ _ _ xa xd xb xc (by omega) xbc (by omega)
    exact ⟨hab,hdc.symm⟩

theorem zero_fibre (A : Int → Prop) (hu : PairUnique A) (x y : Quad)
    (hx : Good A x) (hy : Good A y) (hs : total x=total y)
    (zx : skew x=0) (zy : skew y=0) : x=y := by
  obtain ⟨ex,fx⟩ := zero_shape A hu x hx zx
  obtain ⟨ey,fy⟩ := zero_shape A hu y hy zy
  rcases hx with ⟨xa,_,xc,_,xab,xbc,_⟩
  rcases hy with ⟨ya,_,yc,_,yab,ybc,_⟩
  unfold total at hs
  obtain ⟨ha,hc⟩ := hu _ _ _ _ xa xc ya yc (by omega) (by omega) (by omega)
  cases x; cases y; simp_all

def Fibre (A : Int → Prop) (s h : Int) :=
  {x : Quad // Good A x ∧ total x=s ∧ skew x=h}

def divisor (A : Int → Prop) (s h : Int) (nonzero : h≠0) (x : Fibre A s h) :
    {t : Int // 0<t ∧ t ∣ h} := by
  refine ⟨imbalance x.val, ?_, ?_⟩
  · rcases x.property with ⟨⟨_,_,_,_,ha,hb,hc⟩,_,hs⟩
    have ne : imbalance x.val ≠ 0 := by
      intro z
      simp [skew,z] at hs
      omega
    unfold imbalance at ne ⊢
    omega
  · refine ⟨(x.val.b+x.val.d-x.val.a-x.val.c)*(x.val.a+x.val.d-x.val.b-x.val.c), ?_⟩
    exact x.property.2.2.symm.trans (by simp [skew,Int.mul_assoc])

theorem fibre_injection (A : Int → Prop) (hu : PairUnique A) (s h : Int)
    (nonzero : h≠0) (x y : Fibre A s h)
    (same : divisor A s h nonzero x = divisor A s h nonzero y) : x=y := by
  apply Subtype.ext
  exact pair_recovery A hu x.val y.val x.property.1 y.property.1
    (x.property.2.1.trans y.property.2.1.symm) (congrArg Subtype.val same)

end Erdos41.FourSumDivisorInjection
#print axioms Erdos41.FourSumDivisorInjection.natural_pair_unique
#print axioms Erdos41.FourSumDivisorInjection.canonical
#print axioms Erdos41.FourSumDivisorInjection.zero_fibre
#print axioms Erdos41.FourSumDivisorInjection.fibre_injection
