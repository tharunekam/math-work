import CyclicRuler

/-! Combine explicit regular quadrilateral-free graphs without changing their degrees. -/
namespace Ramsey552.RegularOrders
open Ramsey552.EdgePentagons

def Degree {V : Type} (g : Graph V) (k : Nat) : Prop :=
  ∀ x, ∃ f : Fin k → V, (∀ i j, f i = f j → i=j) ∧ ∀ y, g.adj x y ↔ ∃ i, f i=y

def ExistsAt (k n : Nat) : Prop := ∃ g : Graph (Fin n), Degree g k

def unionAdj {V W : Type} (g : Graph V) (h : Graph W) : Sum V W → Sum V W → Prop
  | .inl x,.inl y => g.adj x y
  | .inr x,.inr y => h.adj x y
  | _,_ => False

def union {V W : Type} (g : Graph V) (h : Graph W) : Graph (Sum V W) where
  adj := unionAdj g h
  symm := by
    intro a b hab
    cases a <;> cases b <;> simp only [unionAdj] at *
    all_goals first | exact g.symm hab | exact h.symm hab | exact hab
  loopless := by
    intro x;cases x with
    | inl a => exact g.loopless a
    | inr a => exact h.loopless a
  unique := by
    intro u v a b neq ua va ub vb
    cases u <;> cases v <;> cases a <;> cases b <;> simp only [unionAdj] at ua va ub vb
    all_goals first | contradiction | skip
    · apply congrArg Sum.inl;exact g.unique (fun eq => neq (congrArg Sum.inl eq)) ua va ub vb
    · apply congrArg Sum.inr;exact h.unique (fun eq => neq (congrArg Sum.inr eq)) ua va ub vb

theorem union_degree {V W : Type} {g : Graph V} {h : Graph W} {k : Nat}
    (hg : Degree g k) (hh : Degree h k) : Degree (union g h) k := by
  intro x
  cases x with
  | inl x =>
    obtain ⟨f,inj,surj⟩ := hg x
    refine ⟨fun i => Sum.inl (f i), fun i j e => inj i j (Sum.inl.inj e), ?_⟩
    intro y;cases y <;> simp [union,unionAdj,surj]
  | inr x =>
    obtain ⟨f,inj,surj⟩ := hh x
    refine ⟨fun i => Sum.inr (f i), fun i j e => inj i j (Sum.inr.inj e), ?_⟩
    intro y;cases y <;> simp [union,unionAdj,surj]

def glue {a b : Nat} : Sum (Fin a) (Fin b) → Fin (a+b)
  | .inl x => ⟨x.val,by have := x.isLt;omega⟩
  | .inr x => ⟨a+x.val,by have := x.isLt;omega⟩

def split {a b : Nat} (x : Fin (a+b)) : Sum (Fin a) (Fin b) :=
  if h : x.val<a then .inl ⟨x.val,h⟩ else .inr ⟨x.val-a,by have := x.isLt;omega⟩

theorem split_glue {a b : Nat} (x : Sum (Fin a) (Fin b)) : split (glue x) = x := by
  cases x with
  | inl i => simp [glue,split,i.isLt]
  | inr i => simp [glue,split]

theorem glue_split {a b : Nat} (x : Fin (a+b)) : glue (split x) = x := by
  by_cases h : x.val<a
  · apply Fin.ext;simp [glue,split,h]
  · apply Fin.ext;simp [glue,split,h];omega

def transport {V W : Type} (g : Graph V) (back : W → V)
    (inj : ∀ x y, back x=back y → x=y) : Graph W where
  adj x y := g.adj (back x) (back y)
  symm := g.symm
  loopless x := g.loopless (back x)
  unique neq ua va ub vb := inj _ _ (g.unique (fun e => neq (inj _ _ e)) ua va ub vb)

theorem transport_degree {V W : Type} {g : Graph V} {k : Nat} (hg : Degree g k)
    (fwd : V → W) (back : W → V) (a : ∀ x, back (fwd x)=x) (b : ∀ y, fwd (back y)=y) :
    Degree (transport g back (fun x y e => by rw [← b x, ← b y, e])) k := by
  intro x;obtain ⟨f,inj,surj⟩ := hg (back x)
  refine ⟨fun i => fwd (f i),?_,?_⟩
  · intro i j e;apply inj
    simpa only [a] using congrArg back e
  · intro y
    change g.adj (back x) (back y) ↔ _
    rw [surj]
    constructor
    · rintro ⟨i,hi⟩;exact ⟨i,(congrArg fwd hi).trans (b y)⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,(a _).symm⟩

theorem sum_order {a b k : Nat} (g : Graph (Sum (Fin a) (Fin b))) (hg : Degree g k) :
    ExistsAt k (a+b) := ⟨_,transport_degree hg glue split split_glue glue_split⟩

theorem add {a b k : Nat} (ha : ExistsAt k a) (hb : ExistsAt k b) : ExistsAt k (a+b) := by
  obtain ⟨g,hg⟩ := ha;obtain ⟨h,hh⟩ := hb
  exact sum_order (union g h) (union_degree hg hh)

theorem ruler_order {k L m : Nat} (s : CyclicRuler.Ruler k L) (large : 2*L<m) :
    ExistsAt k (m+m) := by
  apply sum_order (CyclicRuler.graph s large)
  intro x;cases x with
  | inl x =>
    obtain ⟨f,inj,onto⟩ := CyclicRuler.left_neighbors s large x
    refine ⟨fun i => Sum.inr (f i),fun i j h => inj i j (Sum.inr.inj h),?_⟩
    intro y;cases y <;> simp [CyclicRuler.graph,CyclicRuler.Adj,onto]
  | inr x =>
    obtain ⟨f,inj,onto⟩ := CyclicRuler.right_neighbors s large x
    refine ⟨fun i => Sum.inl (f i),fun i j h => inj i j (Sum.inl.inj h),?_⟩
    intro y;cases y <;> simp [CyclicRuler.graph,CyclicRuler.Adj,onto]

#print axioms union_degree
#print axioms transport_degree
#print axioms add
#print axioms ruler_order
end Ramsey552.RegularOrders
