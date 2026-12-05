import Std

/-! Dense tables of perfect matchings with small row and column color sets.
Two row classes and two shared column classes witness a quadrilateral when
same-color pairs determine equal differences of table entries. -/
namespace Ramsey552.DenseTable

abbrev Vertex (t : Nat) (R : Type u) := Fin t × R

def Adj {R : Type u} (add : R → R → R) (table : Fin t → Fin t → R)
    (E : Fin t → Fin t → Prop) (x y : Vertex t R) : Prop :=
  E x.1 y.1 ∧ add x.2 y.2 = table x.1 y.1

/-- A zero alternating sum in an available rectangle gives two different
common neighbors. The only additive identities needed are displayed. -/
theorem lift {R : Type u} (zero : R) (add sub : R → R → R)
    (left : ∀ x, add zero x = x) (restore : ∀ x y, add (sub x y) y = x)
    (table : Fin t → Fin t → R) (E : Fin t → Fin t → Prop) {i j u v : Fin t}
    (ij : i≠j) (uv : u≠v) (iu : E i u) (ju : E j u) (iv : E i v) (jv : E j v)
    (eq : sub (table j u) (table i u) = sub (table j v) (table i v)) :
    ∃ x y z w : Vertex t R, x≠y ∧ z≠w ∧ Adj add table E x z ∧ Adj add table E y z ∧
      Adj add table E x w ∧ Adj add table E y w := by
  refine ⟨(i,zero),(j,sub (table j u) (table i u)),(u,table i u),(v,table i v),
    fun e => ij (congrArg Prod.fst e),fun e => uv (congrArg Prod.fst e),
    ⟨iu,left _⟩,⟨ju,restore _ _⟩,⟨iv,left _⟩,⟨jv,?_⟩⟩
  change add (sub (table j u) (table i u)) (table i v) = table j v
  rw [eq,restore]

private theorem bound_map {V : Type} (xs : List V) (f : V → Fin d) (nd : xs.Nodup)
    (inj : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) : xs.length ≤ d := by
  have image : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at nd
      simp only [List.map_cons,List.nodup_cons]
      constructor
      · intro inside
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp inside
        have same := inj v (by simp [hv]) x (by simp) eq
        exact nd.1 (same ▸ hv)
      · exact ih nd.2 (fun v hv w hw => inj v (by simp [hv]) w (by simp [hw]))
  have bound := image.length_le_of_subset (l₂:=List.finRange d) (fun x _ => List.mem_finRange x)
  simpa using bound

private theorem collision {V : Type} (xs : List V) (f : V → Fin d) (nd : xs.Nodup)
    (long : d < xs.length) : ∃ x∈xs, ∃ y∈xs, x≠y ∧ f x=f y := by
  apply Classical.byContradiction
  intro no
  have bound := bound_map xs f nd (fun x hx y hy eq => Classical.byContradiction (fun ne => no ⟨x,hx,y,hy,ne,eq⟩))
  omega

private theorem overlap {V : Type} (xs : List V) (P Q : V→Bool) :
    xs.countP P + xs.countP Q ≤ xs.length + (xs.filter (fun x => P x && Q x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : P x <;> cases hq : Q x <;> simp [hp,hq] at * <;> omega

/-- Every dense class graph contains a rectangle of the indicated colors. -/
theorem witness {R : Type u} (zero : R) (add sub : R → R → R)
    (left : ∀ x, add zero x = x) (restore : ∀ x y, add (sub x y) y = x)
    (table : Fin t → Fin t → R) (E : Fin t → Fin t → Prop) [DecidableRel E]
    (row : Fin t → Fin r) (col : Fin t → Fin s)
    (rect : ∀ i j u v, row i=row j → col u=col v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (many : r<t) (dense : t+s<2*k)
    (degree : ∀ i, k≤(List.finRange t).countP (fun j => decide (E i j))) :
    ∃ x y z w : Vertex t R, x≠y ∧ z≠w ∧ Adj add table E x z ∧ Adj add table E y z ∧
      Adj add table E x w ∧ Adj add table E y w := by
  let xs := List.finRange t
  obtain ⟨i,_,j,_,ij,rows⟩ := collision xs row (List.nodup_finRange t) (by simpa [xs] using many)
  let P := fun v => decide (E i v)
  let Q := fun v => decide (E j v)
  let common := xs.filter (fun x => P x && Q x)
  have count := overlap xs P Q
  have p : k≤xs.countP P := degree i
  have q : k≤xs.countP Q := degree j
  have size : xs.length=t := by simp [xs]
  have long : s<common.length := by dsimp only [common]; omega
  obtain ⟨u,hu,v,hv,uv,cols⟩ := collision common col ((List.nodup_finRange t).filter _) long
  have one : E i u ∧ E j u := by simpa [common,List.mem_filter,P,Q,xs] using hu
  have two : E i v ∧ E j v := by simpa [common,List.mem_filter,P,Q,xs] using hv
  exact lift zero add sub left restore table E ij uv one.1 one.2 two.1 two.2 (rect i j u v rows cols)

#print axioms lift
#print axioms witness
end Ramsey552.DenseTable
