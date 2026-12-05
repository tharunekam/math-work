import LeaveMatrix

/-! Quotient row identities for vertex classes in a regular graph with no four-cycle.
Both the adjacency and the zero-codegree indicator are the matrices of the given graph. -/
namespace Ramsey552.QuotientMoments
open EdgePentagons RegularOrders HostDeletion LeaveMatrix

def mark {h : Nat} (i j : Fin h) : Int := if i=j then 1 else 0

noncomputable def size {n h : Nat} (o : Fin n→Fin h) (j : Fin h) :=
  sumF (fun z => mark (o z) j)

noncomputable def row {n h : Nat} (A : Mat n) (o : Fin n→Fin h) (x : Fin n) (j : Fin h) :=
  sumF (fun z => A x z * mark (o z) j)

private theorem scale_right {n : Nat} (f : Fin n→Int) (c : Int) :
    sumF (fun z => f z*c)=sumF f*c := by
  calc
    _ = sumF (fun z=>c*f z) := congrArg sumF (funext (fun i => Int.mul_comm _ _))
    _ = _ := (sum_left_mul c f).trans (Int.mul_comm _ _)

/-- Split a sum over vertices according to their labels. -/
theorem group_sum {n h : Nat} (o : Fin n→Fin h) (f : Fin n→Int) (w : Fin h→Int) :
    sumF (fun x=>f x*w (o x))=
      sumF (fun j=>sumF (fun x=>f x*mark (o x) j)*w j) := by
  have one (x : Fin n) : sumF (fun j=>f x*mark (o x) j*w j)=f x*w (o x) := by
    rw [←marker (o x) (f x*w (o x))]
    congr 1
    funext j
    by_cases eq : j=o x
    · subst j;simp [mark]
    · simp [mark,eq,Ne.symm eq]
  calc
    _ = sumF (fun x=>sumF (fun j=>f x*mark (o x) j*w j)) :=
      congrArg sumF (funext (fun x=>(one x).symm))
    _ = _ := (sum_exchange (fun x j=>f x*mark (o x) j*w j)).trans
      (congrArg sumF (funext (fun j=>scale_right (fun x=>f x*mark (o x) j) (w j))))

theorem degree_row {n h k : Nat} (G : Graph (Fin n)) (regular : Degree G k)
    (o : Fin n→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row (inc G) o x j=b (o x) j) (x : Fin n) :
    sumF (b (o x))=(k:Int) := by
  have grouped := group_sum o (inc G x) (fun _=>1)
  simp only [Int.mul_one] at grouped
  change sumF (inc G x)=sumF (fun j=>row (inc G) o x j) at grouped
  simp only [equitable] at grouped
  exact grouped.symm.trans (HostDegrees.degree_fin G regular x)

private theorem nested {n h : Nat} (A : Mat n) (o : Fin n→Fin h) (x : Fin n) (j : Fin h) :
    row (mul A A) o x j=sumF (fun u => A x u * row A o u j) := by
  unfold row mul
  calc
    _ = sumF (fun z => sumF (fun u => (A x u*A u z)*mark (o z) j)) :=
      congrArg sumF (funext (fun z => (scale_right (fun u=>A x u*A u z) (mark (o z) j)).symm))
    _ = sumF (fun u => sumF (fun z => (A x u*A u z)*mark (o z) j)) := sum_exchange _
    _ = _ := by
      congr 1;funext u
      simp only [Int.mul_assoc]
      exact sum_left_mul _ _

/-- The full quotient of the adjacency square on one class. -/
theorem square_row {n h : Nat} (A : Mat n) (o : Fin n→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row A o x j=b (o x) j) (x : Fin n) (j : Fin h) :
    row (mul A A) o x j=sumF (fun i=>b (o x) i*b i j) := by
  rw [nested]
  simp only [equitable]
  have grouped := group_sum o (A x) (fun i => b i j)
  change _=sumF (fun i=>row A o x i*b i j) at grouped
  simpa only [equitable] using grouped

/-- Summing the actual leave identity produces the diagonal moment used by
the 59-vertex finite search. The explicit leave hypothesis counts neighbors
in the same component; a cycle component contributes exactly two. -/
theorem diagonal {n h k : Nat} (G : Graph (Fin n)) (regular : Degree G k)
    (o : Fin n→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row (inc G) o x j=b (o x) j) (x : Fin n)
    (leave_two : row (entry G) o x (o x)=2) :
    sumF (fun i=>b (o x) i*b i (o x))=size o (o x)+(k:Int)-3 := by
  let j := o x
  have diagSum : sumF (fun z=> (if x=z then (k:Int)-1 else 0) * mark (o z) j)=(k:Int)-1 := by
    calc
      _ = sumF (fun z=>if z=x then (k:Int)-1 else 0) := by
        congr 1;funext z
        by_cases eq : z=x
        · subst z;simp [j,mark]
        · simp [eq,Ne.symm eq]
      _ = _ := marker x _
  have point (z : Fin n) :
      mul (inc G) (inc G) x z * mark (o z) j + entry G x z * mark (o z) j =
        mark (o z) j + (if x=z then (k:Int)-1 else 0)*mark (o z) j := by
    rw [←Int.add_mul,identity G regular x z,Int.add_mul,Int.one_mul]
  have total_eq := congrArg sumF (funext point)
  simp only [sum_add,diagSum] at total_eq
  change row (mul (inc G) (inc G)) o x (o x)+row (entry G) o x (o x)=size o (o x)+((k:Int)-1) at total_eq
  rw [square_row (inc G) o b equitable,leave_two] at total_eq
  omega

private theorem mass {n h : Nat} (A : Mat n) (o : Fin n→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row A o x j=b (o x) j) (i j : Fin h) :
    sumF (fun x=>mark (o x) i * row A o x j)=size o i*b i j := by
  calc
    _ = sumF (fun x=>mark (o x) i * b i j) := by
      congr 1; funext x
      by_cases e : o x=i <;> simp [mark,e,equitable]
    _ = _ := scale_right _ _

/-- The two incidence counts between any two labeled classes agree. -/
theorem balance {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row (inc G) o x j=b (o x) j) (i j : Fin h) :
    size o i*b i j=size o j*b j i := by
  have expand (i j : Fin h) :
      size o i*b i j = sumF (fun x=>sumF (fun z=>mark (o x) i*(inc G x z*mark (o z) j))) := by
    rw [←mass (inc G) o b equitable]
    unfold row
    exact congrArg sumF (funext (fun x=>(sum_left_mul _ _).symm))
  have sym (x z : Fin n) :
      mark (o x) i*(inc G x z*mark (o z) j)=mark (o z) j*(inc G z x*mark (o x) i) := by
    rw [inc_symmetric G x z]; grind
  rw [expand i j,expand j i,sum_exchange]
  congr 1;funext z;congr 1;funext x;exact sym x z

/-- The leave really contributes two to the diagonal moment when these are
the two neighbors of the given vertex in its own cycle component. -/
theorem leave_pair {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h)
    {x a b : Fin n} (distinct : a≠b) (oa : o a=o x) (ob : o b=o x)
    (pair : ∀z, Leave G x z ↔ z=a ∨ z=b) : row (entry G) o x (o x)=2 := by
  have point (z : Fin n) : entry G x z*mark (o z) (o x)=
      (if z=a then 1 else 0)+(if z=b then 1 else 0) := by
    by_cases za : z=a
    · subst z;simp [entry,mark,pair,distinct,oa]
    · by_cases zb : z=b
      · subst z;simp [entry,mark,pair,za,ob]
      · simp [entry,mark,pair,za,zb]
  unfold row
  rw [show (fun z=>entry G x z*mark (o z) (o x))=_ from funext point,sum_add,marker,marker]
  decide

theorem degree_eight_moment {h : Nat} (G : Graph (Fin 59)) (regular : Degree G 8)
    (o : Fin 59→Fin h) (b : Fin h→Fin h→Int)
    (equitable : ∀ x j,row (inc G) o x j=b (o x) j) {x u v : Fin 59}
    (distinct : u≠v) (ou : o u=o x) (ov : o v=o x)
    (pair : ∀z, Leave G x z ↔ z=u ∨ z=v) :
    sumF (b (o x))=8 ∧ sumF (fun i=>b (o x) i*b i (o x))=size o (o x)+5 := by
  have diag := diagonal G regular o b equitable x (leave_pair G o distinct ou ov pair)
  exact ⟨degree_row G regular o b equitable x,by omega⟩

#print axioms balance
#print axioms leave_pair
#print axioms degree_eight_moment
#print axioms degree_row
#print axioms square_row
#print axioms diagonal
end Ramsey552.QuotientMoments
