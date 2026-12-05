import LeaveMatrix

/-! Commutation gives a wave equation on every pair of actual leave cycles.
Its cyclic row sums are constant, giving the corresponding equitable quotient entry. -/
namespace Ramsey552.CycleBlocks
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleTransport

structure Cycle {n : Nat} (G : Graph (Fin n)) (d : Nat) where
  pos : 0<d
  vertex : Int → Fin n
  periodic : ∀i, vertex (i+d)=vertex i
  distinct : ∀i, vertex (i+1)≠vertex (i-1)
  neighbors : ∀i z, Leave G (vertex i) z ↔ z=vertex (i+1) ∨ z=vertex (i-1)

private theorem eval {n d : Nat} {G : Graph (Fin n)} (C : Cycle G d) (x : Int)
    (f : Fin n → Int) : sumF (fun z=>entry G (C.vertex x) z*f z)=
      f (C.vertex (x+1))+f (C.vertex (x-1)) := by
  classical
  let a := C.vertex (x+1)
  let b := C.vertex (x-1)
  have sep : a≠b := C.distinct x
  have tr (z : Fin n) : entry G (C.vertex x) z*f z=
      (if z=a then f a else 0)+(if z=b then f b else 0) := by
    unfold entry;rw [C.neighbors]
    by_cases ea : z=a <;> by_cases eb : z=b <;> simp_all [a,b]
  simp only [tr,sum_add,marker]
  rfl

noncomputable def block {n a b : Nat} {G : Graph (Fin n)} (C : Cycle G a) (D : Cycle G b) :
    Table := fun x y=>inc G (C.vertex x) (D.vertex y)

theorem wave {n k a b : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    (C : Cycle G a) (D : Cycle G b) : ShiftComm (block C D) 1 := by
  intro x y
  let u := C.vertex x
  let v := D.vertex y
  have comm := commute G reg u v
  unfold mul at comm
  have tr (z : Fin n) : inc G u z*entry G z v=entry G v z*inc G u z := by
    have e : entry G z v=entry G v z := by unfold entry;rw [leave_sym G z v]
    rw [e,Int.mul_comm]
  simp only [tr] at comm
  change sumF (fun z => entry G (D.vertex y) z * inc G u z) =
    sumF (fun z => entry G (C.vertex x) z * inc G z v) at comm
  rw [eval D y (fun z=>inc G u z),eval C x (fun z=>inc G z v)] at comm
  exact comm.symm

private theorem delta (N : Nat) (g : Int→Int) (s : Int) :
    total N (fun j=>g (s+(j:Int)+1)-g (s+j))=g (s+N)-g s := by
  induction N with
  | zero => simp [total]
  | succ m ih => simp only [total,ih,Int.natCast_succ,←Int.add_assoc];omega

private theorem total_add (N : Nat) (f g : Nat→Int) :
    total N (fun i=>f i+g i)=total N f+total N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem total_sub (N : Nat) (f g : Nat→Int) :
    total N (fun i=>f i-g i)=total N f-total N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem rotate {d : Nat} (g : Int→Int) (per : ∀i,g (i+d)=g i) (s : Int) :
    total d (fun j=>g (s+(j:Int)+1))=total d (fun j=>g (s+j)) := by
  have step := delta d g s
  rw [total_sub,per] at step;omega

private theorem harmonic {d : Nat} (pos : 0<d) (f : Int→Int) (per : ∀i,f (i+d)=f i)
    (sum : ∀i,f (i+1)+f (i-1)=f i+f i) (x : Int) : f (x+1)=f x := by
  have changeStep (m : Nat) : f (x+(m:Int)+1)-f (x+m)=f (x+1)-f x := by
    induction m with
    | zero => simp
    | succ m ih =>
      have rel := sum (x+(m:Int)+1)
      rw [show x+(m:Int)+1-1=x+m by omega] at rel
      simp only [Int.natCast_succ,←Int.add_assoc];omega
  have linear (m : Nat) : f (x+(m:Int))=f x+m*(f (x+1)-f x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have rel := changeStep m
      simp only [Int.natCast_succ,←Int.add_assoc,Int.add_mul,Int.one_mul]
      omega
  have eq := linear d
  rw [per] at eq
  have zero : (d:Int)*(f (x+1)-f x)=0 := by omega
  cases Int.mul_eq_zero.mp zero with
  | inl h => omega
  | inr h => omega

/-- The number of original neighbors in a target leave cycle is constant
along an entire source leave cycle when its cyclic indexing is injective on
one period. The conclusion for the cyclic sum also holds without injectivity. -/
theorem equitable_step {n k a b : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    (C : Cycle G a) (D : Cycle G b) (x : Int) :
    total b (fun j=>block C D (x+1) j)=total b (fun j=>block C D x j) := by
  let B := block C D
  let f := fun i:Int=>total b (fun j=>B i (j:Int))
  have key (i : Int) : f (i+1)+f (i-1)=f i+f i := by
    have w := wave reg C D
    have pt : (fun j : Nat=>B (i+1) j+B (i-1) j)=(fun j : Nat=>B i (j+1)+B i (j-1)) := by
      funext j;exact w i j
    have per (z : Int) : B i (z+b)=B i z := by simp [B,block,D.periodic]
    have plus := rotate (B i) per 0
    have minus := rotate (B i) per (-1)
    have u (j : Nat) : (-1:Int)+(j:Int)=j-1 := by omega
    simp only [Int.zero_add] at plus
    simp only [u,Int.sub_add_cancel] at minus
    unfold f
    rw [←total_add,pt,total_add,plus,←minus]
  apply harmonic C.pos f _ key x
  intro i;simp [f,B,block,C.periodic]

/-- If the source period does not divide the target period, a source vertex
has at most one distinct neighbor on the target cycle. -/
theorem nondivisor {n k a b : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    (C : Cycle G a) (D : Cycle G b) (exactPeriod : ∀i j,C.vertex i=C.vertex j → (a:Int)∣i-j)
    (nondiv : ¬(a:Int)∣(b:Int)) (x j h : Int)
    (first : G.adj (C.vertex x) (D.vertex j))
    (second : G.adj (C.vertex x) (D.vertex h)) : D.vertex j=D.vertex h := by
  classical
  let B := block C D
  have bit : Binary B := by intro i l;unfold B block inc;split <;> simp
  have per := period_from_columns B bit (wave reg C D) b
    (fun i l=>by simp [B,block,D.periodic])
  have moved (y : Int) (adj : G.adj (C.vertex x) (D.vertex y)) :
      G.adj (C.vertex (x+b)) (D.vertex y) := by
    have e := per x y
    by_cases yes : G.adj (C.vertex (x+b)) (D.vertex y)
    · exact yes
    · simp [B,block,inc,yes,adj] at e
  have sep : C.vertex x≠C.vertex (x+b) := by
    intro eq
    have dv := exactPeriod (x+b) x eq.symm
    rw [show x+(b:Int)-x=b by omega] at dv;exact nondiv dv
  exact G.unique sep first (moved j first) second (moved h second)

/-- Sum a vertex weight over the two actual neighbors in a charted leave cycle. -/
theorem neighbor_sum {n d : Nat} {G : Graph (Fin n)} (C : Cycle G d) (x : Int)
    (f : Fin n→Int) : sumF (fun z=>entry G (C.vertex x) z*f z)=
      f (C.vertex (x+1))+f (C.vertex (x-1)) := eval C x f

/-- A periodic integral harmonic function on a cycle has equal values at
successive indices. -/
theorem harmonic_step {d : Nat} (pos : 0<d) (f : Int→Int) (per : ∀i,f (i+d)=f i)
    (sum : ∀i,f (i+1)+f (i-1)=f i+f i) (x : Int) : f (x+1)=f x :=
  harmonic pos f per sum x

#print axioms wave
#print axioms equitable_step
#print axioms nondivisor
end Ramsey552.CycleBlocks
