import MatchingOrder
import CycleCharts

/-! A centered integral matrix on the original vertex labels realizes the
even-degree trace obstruction without choosing representatives of matching pairs. -/
namespace Ramsey552.MatchingCubic
open EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave MatchingOrder LeaveAction

noncomputable def centered {n : Nat} (G : Graph (Fin n)) (k : Nat)
    (mate : Fin n→Fin n) (i j : Fin n) : Int :=
  (n:Int)*(inc G i j+inc G (mate i) j)-2*k

private theorem sum_const (n : Nat) (z : Int) : sumF (fun _ : Fin n=>z)=(n:Int)*z := by
  have e := sum_left_mul z (fun _ : Fin n=>(1:Int))
  simp only [Int.mul_one,CycleCharts.sum_one] at e
  exact e.trans (Int.mul_comm _ _)

private theorem sum_sub {n : Nat} (f g : Fin n→Int) :
    sumF (fun i=>f i-g i)=sumF f-sumF g := by
  have e := sum_add (fun i=>f i-g i) g
  have f0 : (fun i=>f i-g i+g i)=f := by funext i;omega
  rw [f0] at e
  omega

theorem symmetric {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (i j : Fin n) :
    centered G k mate i j=centered G k mate j i := by
  unfold centered
  rw [inc_symmetric G i j,←commutes reg h i j,inc_symmetric G i (mate j)]

private theorem constant_rows {n k : Nat} {G : Graph (Fin n)}
    {mate : Fin n→Fin n} (h : IsMatching G mate) (i j : Fin n) :
    centered G k mate (mate i) j=centered G k mate i j := by
  unfold centered;rw [involution h,Int.add_comm]

private theorem zero_column {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (j : Fin n) :
    sumF (fun i=>centered G k mate i j)=0 := by
  have e : (fun i=>centered G k mate i j)=(fun i=>centered G k mate j i) :=
    funext (fun i=>symmetric reg h i j)
  have degree (i : Fin n) : sumF (inc G i)=(k:Int) := HostDegrees.degree_fin G reg i
  rw [e]
  unfold centered
  rw [sum_sub,sum_left_mul,sum_add,sum_const,degree,degree]
  grind +ring

theorem trace {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (even : k%2=0) :
    sumF (fun i=>centered G k mate i i)= -2*(n:Int)*k := by
  have e (i : Fin n) : centered G k mate i i= -(2*(k:Int)) := by
    have mateEntry := mate_incidence reg h i
    rw [even] at mateEntry
    unfold centered
    rw [inc_symmetric G (mate i) i,mateEntry]
    simp [inc,G.loopless]
  rw [congrArg sumF (funext e),sum_const]
  grind +ring

private theorem stable {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (f : Fin n→Int) (co : ∀i,f (mate i)=f i)
    (i : Fin n) : act (inc G) f (mate i)=act (inc G) f i := by
  have e := commute_vector G reg f i
  rw [matching_action h] at e
  have F : act (entry G) f=f := funext (fun j=>(matching_action h f j).trans (co j))
  rwa [F] at e

private theorem preserve_sum {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k) (f : Fin n→Int) :
    sumF (act (inc G) f)=(k:Int)*sumF f := by
  unfold act
  rw [sum_exchange]
  have pt (j : Fin n) : sumF (fun i=>inc G i j*f j)=(k:Int)*f j := by
    have sw : (fun i=>inc G i j*f j)=(fun i=>f j*inc G j i) := by
      funext i;rw [inc_symmetric G i j,Int.mul_comm]
    rw [sw,sum_left_mul]
    have d : sumF (inc G j)=(k:Int) := HostDegrees.degree_fin G reg j
    rw [d,Int.mul_comm]
  rw [congrArg sumF (funext pt),sum_left_mul]

private theorem on_centered {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (f : Fin n→Int)
    (co : ∀i,f (mate i)=f i) (mass : sumF f=0) (v : Fin n) :
    act (centered G k mate) f v=2*(n:Int)*act (inc G) f v := by
  have expand (i : Fin n) : centered G k mate v i*f i=
      (n:Int)*(inc G v i*f i+inc G (mate v) i*f i)-2*k*f i := by
    unfold centered;grind +ring
  unfold act
  rw [congrArg sumF (funext expand),sum_sub,sum_left_mul,sum_left_mul,sum_add,mass,Int.mul_zero]
  have same := stable reg h f co v
  unfold act at same
  rw [same]
  grind +ring

/-- The cubic polynomial on the actual integer matrix, evaluated on each column. -/
theorem cubic {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (i j : Fin n) :
    mul (centered G k mate) (mul (centered G k mate) (centered G k mate)) i j =
      4*(n:Int)*n*((k:Int)-2)*centered G k mate i j := by
  let F := fun v=>centered G k mate v j
  have co : ∀v,F (mate v)=F v := fun v=>constant_rows h v j
  have mass : sumF F=0 := zero_column reg h j
  have once : act (centered G k mate) F=(fun v=>2*(n:Int)*act (inc G) F v) :=
    funext (on_centered reg h F co mass)
  have nextco := stable reg h F co
  have nextmass : sumF (act (inc G) F)=0 := by rw [preserve_sum reg,mass,Int.mul_zero]
  have twice := on_centered reg h (act (inc G) F) nextco nextmass i
  have sq := square_on_pairs reg h F co i
  rw [mass,Int.zero_add] at sq
  change act (centered G k mate) (act (centered G k mate) F) i=_
  rw [once,scale,twice,sq]
  unfold F
  grind +ring

#print axioms symmetric
#print axioms trace
#print axioms cubic
end Ramsey552.MatchingCubic
