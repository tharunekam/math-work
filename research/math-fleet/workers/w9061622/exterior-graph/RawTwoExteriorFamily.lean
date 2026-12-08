module

public import UniformOddSquares
public import LinearExteriorSize

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

/-- The marked vertices occupy the first 4p slots, and every remaining
vertex is exterior. The degrees in the raw host are required only to be odd. -/
structure TwoExterior (p s : Nat) where
  graph : Graph (4*p+s)
  label : Fin p → Fin 4 → Fin (4*p)
  cover : ∀ u, ∃ i a, label i a=u
  injective : ∀ i, HostCubic.Injective (label i)
  whole : ∀ i, HostCubic.wholeLeave (fun u v => graph.edge u v=true) (fun a => Fin.castAdd s (label i a))
  odd : ∀ i a, degree graph (Fin.castAdd s (label i a))%2=1
  two : ∀ u : Fin (4*p), finiteSum (fun w : Fin s => adjacency graph (Fin.castAdd s u) (Fin.natAdd (4*p) w))=2

def pack {m n : Nat} : Sum (Fin m) (Fin n) → Fin (m+n)
  | .inl u => Fin.castAdd n u
  | .inr w => Fin.natAdd m w

private noncomputable def unpack {m n : Nat} : Fin (m+n) → Sum (Fin m) (Fin n) := Fin.addCases Sum.inl Sum.inr

private theorem inv {m n : Nat} (v : Sum (Fin m) (Fin n)) : unpack (pack v)=v := by
  cases v <;> simp [pack,unpack,Fin.addCases_left,Fin.addCases_right]

private theorem onto {m n : Nat} (u : Fin (m+n)) : pack (unpack u)=u := by
  refine Fin.addCases ?_ ?_ u <;> intro j <;> simp [unpack,pack,Fin.addCases_left,Fin.addCases_right]

private theorem pack_inj {m n : Nat} {u v : Sum (Fin m) (Fin n)} (h : pack u=pack v) : u=v :=
  (inv u).symm.trans ((congrArg unpack h).trans (inv v))

private theorem left_inj {m n : Nat} {x y : Fin m} (h : Fin.castAdd n x=Fin.castAdd n y) : x=y :=
  Fin.ext (congrArg (fun z : Fin (m+n) => z.val) h)

private theorem split_sum {m n : Nat} (f : Fin (m+n) → Nat) :
    finiteSum (fun u => f (Fin.castAdd n u))+finiteSum (fun w => f (Fin.natAdd m w))=finiteSum f := by
  let left := (List.finRange m).map (Fin.castAdd n)
  let right := (List.finRange n).map (Fin.natAdd m)
  have nl : left.Nodup := List.Pairwise.map _ (fun _ _ ne e => ne (left_inj e)) (List.nodup_finRange _)
  have nr : right.Nodup := List.Pairwise.map _ (fun x y ne e => by
    have z : m+x.val=m+y.val := congrArg Fin.val e
    exact ne (Fin.ext (Nat.add_left_cancel z))) (List.nodup_finRange _)
  have na : (left++right).Nodup := List.nodup_append.mpr ⟨nl,nr,by
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have z : x.val=m+y.val := congrArg Fin.val eq
    omega⟩
  have perm : (left++right).Perm (List.finRange (m+n)) := by
    apply (List.perm_ext_iff_of_nodup na (List.nodup_finRange _)).mpr
    intro x
    constructor
    · exact fun _ => List.mem_finRange _
    · intro _
      refine Fin.addCases ?_ ?_ x
      · intro i
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
      · intro j
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  have swap (l r : List (Fin (m+n))) (h : l.Perm r) : onList f l=onList f r := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [onList,ih]
    | swap _ _ _ => simp [onList]; omega
    | trans _ _ ab bc => exact ab.trans bc
  have append (l r : List (Fin (m+n))) : onList f (l++r)=onList f l+onList f r := by
    induction l with
    | nil => simp [onList]
    | cons a l ih => simp [onList,ih,Nat.add_assoc]
  have map {k : Nat} (g : Fin k → Fin (m+n)) (xs : List (Fin k)) :
      onList f (xs.map g)=onList (fun x => f (g x)) xs := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [onList,ih]
  have equal := swap _ _ perm
  rw [append,map,map] at equal
  exact equal

private def rawSquare {p s : Nat} (T : TwoExterior p s) (i : Fin p) : Square T.graph :=
  ⟨fun a => Fin.castAdd s (T.label i a),fun {_ _} h => T.injective i (left_inj h),T.whole i⟩

/-- The common parameter q is derived from the original host. The resulting
family uses the original graph and the original labelled vertices. -/
theorem normalize_two_exterior {p s : Nat} (T : TwoExterior p s) (hp : 0<p) :
    ∃ q, q%2=0 ∧ (∀ i a,degree T.graph (Fin.castAdd s (T.label i a))=q+3) ∧
      ∃ F : Family p s q, F.label=T.label ∧ ∀ v w,F.adjacent v w=T.graph.edge (pack v) (pack w) := by
  let base : Fin p := ⟨0,hp⟩
  let D := degree T.graph (Fin.castAdd s (T.label base 0))
  have equal (i : Fin p) (a : Fin 4) : degree T.graph (Fin.castAdd s (T.label i a))=D :=
    odd_squares_same_degree (rawSquare T i) (rawSquare T base) (T.odd i) (T.odd base) a 0
  have at_u (u : Fin (4*p)) : degree T.graph (Fin.castAdd s u)=D := by
    obtain ⟨i,a,rfl⟩ := T.cover u
    exact equal i a
  have deg (u : Fin (4*p)) :
      finiteSum (fun z => adjacency T.graph (Fin.castAdd s u) (Fin.castAdd s z))+
      finiteSum (fun w => adjacency T.graph (Fin.castAdd s u) (Fin.natAdd (4*p) w))=D :=
    (split_sum _).trans (at_u u)
  have baseDeg := deg (T.label base 0)
  rw [T.two] at baseDeg
  have odd : D%2=1 := T.odd base 0
  let q := D-3
  have repr : D=q+3 := by dsimp [q]; omega
  have even : q%2=0 := by omega
  let F : Family p s q := {
    adjacent := fun v w => T.graph.edge (pack v) (pack w)
    symmetric := fun _ _ => T.graph.symm _ _
    loopless := fun _ => T.graph.loopless _
    squareFree := fun _ _ _ _ diff h₁ h₂ h₃ h₄ =>
      pack_inj (T.graph.square _ _ _ _ (fun e => diff (pack_inj e)) h₁ h₂ h₃ h₄)
    label := T.label
    cover := T.cover
    injective := T.injective
    leave := fun i a v ne => by
      have diff : pack (.inl (T.label i a) : Vertex p s)≠pack v := fun e => ne (pack_inj e)
      have cl := T.whole i a (pack v) diff
      constructor
      · intro none
        have raw : ¬∃ z,T.graph.edge (Fin.castAdd s (T.label i a)) z=true ∧ T.graph.edge (pack v) z=true := by
          rintro ⟨z,one,two⟩
          apply none
          refine ⟨unpack z,?_,?_⟩
          · change T.graph.edge (Fin.castAdd s (T.label i a)) (pack (unpack z : Vertex p s))=true
            rw [onto]
            exact one
          · change T.graph.edge (pack v) (pack (unpack z : Vertex p s))=true
            rw [onto]
            exact two
        obtain ⟨b,eq,par⟩ := cl.mp raw
        exact ⟨b,pack_inj eq,par⟩
      · rintro ⟨b,eq,par⟩ ⟨z,one,two⟩
        exact (cl.mpr ⟨b,congrArg pack eq,par⟩) ⟨pack z,one,two⟩
    exteriorDegree := T.two
    degree := fun u => (deg u).trans repr
  }
  exact ⟨q,even,fun i a => (equal i a).trans repr,F,rfl,fun _ _ => rfl⟩

/-- The linear bound applies to arbitrary odd marked degrees in the raw
host. Its parameter is pinned to the actual degree of every marked vertex. -/
theorem raw_exterior_size {p s : Nat} (T : TwoExterior p s) (hp : 0<p) :
    ∃ q, q%2=0 ∧ (∀ i a,degree T.graph (Fin.castAdd s (T.label i a))=q+3) ∧ s≤6*q+9 := by
  obtain ⟨q,even,deg,F,_,_⟩ := normalize_two_exterior T hp
  exact ⟨q,even,deg,exterior_size_linear F even hp⟩

#print axioms normalize_two_exterior
#print axioms raw_exterior_size

end Erdos552.RawSquareHost
