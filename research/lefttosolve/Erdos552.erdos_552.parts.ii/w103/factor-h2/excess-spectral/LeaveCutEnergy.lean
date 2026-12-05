import MatchingCubic
import LeaveDegree
import LeaveEquitable

/-! Exact zero-codegree leave cut energy at every order and degree. -/
namespace Ramsey552.LeaveCutEnergy
open EdgePentagons RegularOrders HostDeletion LeaveMatrix LeaveAction

def dot {n : Nat} (f g : Fin n→Int) : Int := sumF (fun i=>f i*g i)

theorem sum_const (n : Nat) (x : Int) : sumF (fun _ : Fin n=>x)=(n:Int)*x := by
  have e:=sum_left_mul x (fun _ : Fin n=>(1:Int))
  simp only [Int.mul_one,CycleCharts.sum_one] at e
  exact e.trans (Int.mul_comm _ _)

theorem sum_sub {n : Nat} (f g : Fin n→Int) :
    sumF (fun i=>f i-g i)=sumF f-sumF g := by
  have eq:=sum_add (fun i=>f i-g i) g
  have pt (i : Fin n) : f i-g i+g i=f i := by omega
  rw [congrArg sumF (funext pt)] at eq;omega

theorem adjoint {n : Nat} (M : Mat n) (sym : ∀i j,M i j=M j i) (f g : Fin n→Int) :
    dot f (act M g)=dot (act M f) g := by
  unfold dot act
  simp only [←sum_left_mul]
  rw [sum_exchange]
  congr 1;funext j
  rw [Int.mul_comm (sumF _),←sum_left_mul]
  congr 1;funext i
  rw [sym i j]
  grind +ring

theorem mass {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (f : Fin n→Int) :
    sumF (act (inc G) f)=(k:Int)*sumF f := by
  have eq:=adjoint (inc G) (inc_symmetric G) (fun _=>1) f
  have pt (x : Fin n) : act (inc G) (fun _=>1) x=(k:Int) := by
    unfold act;simp only [Int.mul_one];exact HostDegrees.degree_fin G reg x
  simpa only [dot,Int.one_mul,pt,sum_left_mul] using eq

def bit (b : Bool) : Int := if b then 1 else 0
theorem bit_square (b : Bool) : bit b*bit b=bit b := by cases b <;> decide

/-- Counts leave edges directed from vertices tagged true to vertices tagged false. -/
noncomputable def crossing {n : Nat} (G : Graph (Fin n)) (side : Fin n→Bool) : Int :=
  dot (fun i=>bit (side i)) (act (entry G) (fun j=>1-bit (side j)))

/-- A cut identity for genuine original-neighbor counts. -/
theorem energy {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (side : Fin n→Bool) :
    let u:=fun i=>bit (side i)
    let s:=sumF u
    let counts:=act (inc G) u
    crossing G side=((n:Int)-(k:Int)*k)*s-s*s+dot counts counts := by
  let u:=fun i=>bit (side i)
  let s:=sumF u
  let a:=act (inc G) u
  let L:=entry G
  let A:=inc G
  let d:=(n:Int)-(k:Int)*k+k-1
  have de (i : Fin n) : sumF (L i)=d := by have e:=LeaveDegree.leave_total G reg i;dsimp [d,L];omega
  have sub (i : Fin n) : act L (fun j=>1-u j) i=d-act L u i := by
    unfold act
    have eq (j : Fin n) : L i j*(1-u j)=L i j-(L i j*u j) := by grind +ring
    rw [congrArg sumF (funext eq),sum_sub,de]
  have cut : crossing G side=d*s-dot u (act L u) := by
    change sumF (fun i=>u i*act L (fun j=>1-u j) i)=_
    have eq (i : Fin n) : u i*act L (fun j=>1-u j) i=d*u i-u i*act L u i := by
      rw [sub];grind +ring
    rw [congrArg sumF (funext eq),sum_sub,sum_left_mul];rfl
  have pt (i : Fin n) : u i*act A a i+u i*act L u i=s*u i+((k:Int)-1)*u i := by
    have eq:=identity_vector G reg u i
    have sq : u i*u i=u i := bit_square _
    change act A a i+act L u i=s+((k:Int)-1)*u i at eq
    grind +ring
  have moment:=congrArg sumF (funext pt)
  simp only [sum_add,sum_left_mul] at moment
  change dot u (act A a)+dot u (act L u)=s*s+((k:Int)-1)*s at moment
  rw [adjoint A (inc_symmetric G)] at moment
  change crossing G side=((n:Int)-(k:Int)*k)*s-s*s+dot a a
  rw [cut]
  dsimp only [d]
  change dot a a+dot u (act L u)=_ at moment
  grind +ring

theorem nonnegative {n : Nat} (f : Fin n→Int) (p : ∀i,0≤f i) : 0≤sumF f := by
  have non (m : Nat) (g : Nat→Int) (he : ∀i<m,0≤g i) : 0≤CutIncidence.total m g := by
    induction m with
    | zero => exact Int.le_refl 0
    | succ m ih =>
      have lo:=ih (fun i hi=>he i (by omega))
      have hi:=he m (by omega)
      simp only [CutIncidence.total];omega
  unfold sumF;apply non;intro i hi;simp only [dif_pos hi];exact p _

/-- Sharp least-square bound including the integer rounding term. Every integer quotient is allowed. -/
theorem rounded {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (side : Fin n→Bool)
    (q r : Int) (divide : (k:Int)*sumF (fun i=>bit (side i))=(n:Int)*q+r) :
    let s:=sumF (fun i=>bit (side i))
    ((n:Int)-(k:Int)*k)*s*((n:Int)-s)+r*((n:Int)-r)≤(n:Int)*crossing G side := by
  let u:=fun i=>bit (side i)
  let s:=sumF u
  let a:=act (inc G) u
  let surplus (i : Fin n):=(a i-q)*(a i-q-1)
  have non (i : Fin n) : 0≤surplus i := by
    dsimp [surplus]
    by_cases le : a i ≤ q
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have sc:=nonnegative surplus non
  have ex (i : Fin n) : surplus i=a i*a i-(2*q+1)*a i+q*(q+1) := by dsimp [surplus];grind +ring
  rw [congrArg sumF (funext ex),sum_add,sum_sub,sum_left_mul,sum_const] at sc
  have ma:=mass G reg u
  change sumF a=(k:Int)*s at ma
  rw [ma] at sc
  change 0≤dot a a-(2*q+1)*((k:Int)*s)+(n:Int)*(q*(q+1)) at sc
  have en:=energy G reg side
  change crossing G side=((n:Int)-(k:Int)*k)*s-s*s+dot a a at en
  change (k:Int)*s=(n:Int)*q+r at divide
  have delta : (n:Int)*crossing G side-(((n:Int)-(k:Int)*k)*s*((n:Int)-s)+r*((n:Int)-r))=
      (n:Int)*(dot a a-(2*q+1)*((k:Int)*s)+(n:Int)*(q*(q+1))) := by
    rw [en,show r=(k:Int)*s-(n:Int)*q by omega]
    grind +ring
  have h:=Int.mul_nonneg (show (0:Int)≤n by omega) sc
  change ((n:Int)-(k:Int)*k)*s*((n:Int)-s)+r*((n:Int)-r)≤(n:Int)*crossing G side
  omega

/-- The unrounded bound, with a positive right side on every proper nonempty cut above k². -/
theorem expansion {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (side : Fin n→Bool) :
    let s:=sumF (fun i=>bit (side i))
    ((n:Int)-(k:Int)*k)*s*((n:Int)-s)≤(n:Int)*crossing G side := by
  by_cases hn:n=0
  · subst n
    change (0-(k:Int)*k)*0*(0-0)≤(0:Int)*_
    simp
  let s:=sumF (fun i=>bit (side i))
  let w:=(k:Int)*s
  let q:=w/(n:Int)
  let r:=w%(n:Int)
  have qr : w=(n:Int)*q+r := by
    exact (Int.mul_ediv_add_emod w n).symm
  have near:=rounded G reg side q r qr
  have lo : 0≤r:=Int.emod_nonneg _ (by omega)
  have hi : r<(n:Int):=Int.emod_lt_of_pos _ (by omega)
  have term:=Int.mul_nonneg lo (Int.sub_nonneg.mpr (Int.le_of_lt hi))
  dsimp only at near ⊢
  omega

private theorem size_pos {n : Nat} (side : Fin n→Bool) (x : Fin n) (member : side x=true) :
    0<sumF (fun i=>bit (side i)) := by
  let delta (i : Fin n) : Int:=if i=x then 1 else 0
  have pt (i : Fin n) : 0≤bit (side i)-delta i := by
    by_cases eq:i=x
    · subst i; simp [delta,member,bit]
    · cases h : side i <;> simp [delta,eq,bit]
  have positive:=nonnegative _ pt
  rw [sum_sub] at positive
  have ed : sumF delta=1 := marker x 1
  omega

private theorem size_lt {n : Nat} (side : Fin n→Bool) (x : Fin n) (miss : side x=false) :
    sumF (fun i=>bit (side i))<(n:Int) := by
  have pos:=size_pos (fun i=> !(side i)) x (by simp [miss])
  have eq (i : Fin n) : bit (!(side i))=1-bit (side i) := by cases side i <;> decide
  rw [congrArg sumF (funext eq),sum_sub,sum_const] at pos
  omega

theorem crossing_pos {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (above : k*k<n) (side : Fin n→Bool) (x y : Fin n) (hx : side x=true)
    (hy : side y=false) : 0<crossing G side := by
  have lo:=size_pos side x hx
  have hi:=size_lt side y hy
  have band : 0<(n:Int)-(k:Int)*k := by
    have z : ((k*k:Nat):Int)<(n:Int) := by omega
    simpa only [Int.natCast_mul] using (Int.sub_pos_of_lt z)
  have both:=Int.mul_pos (Int.mul_pos band lo) (Int.sub_pos_of_lt hi)
  have exp:=expansion G reg side
  dsimp only at exp
  have pos:=Int.lt_of_lt_of_le both exp
  apply Classical.byContradiction
  intro bad
  have opp:=Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤n by omega) (show crossing G side≤0 by omega)
  omega

/-- The actual zero-codegree graph is connected once n exceeds k². -/
theorem connected {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (above : k*k<n)
    (x y : Fin n) : LeaveEquitable.Reach G x y := by
  classical
  let side (i : Fin n) := decide (LeaveEquitable.Reach G x i)
  apply Classical.byContradiction
  intro no
  have hx : side x=true := by simp [side,LeaveEquitable.Reach.refl]
  have hy : side y=false := by simp [side,no]
  have pos:=crossing_pos G reg above side x y hx hy
  have pt (i : Fin n) : bit (side i)*act (entry G) (fun j=>1-bit (side j)) i=0 := by
    by_cases ri : LeaveEquitable.Reach G x i
    · have zeros (j : Fin n) : entry G i j*(1-bit (side j))=0 := by
        by_cases ij : Leave G i j
        · have reached:=ri.step ij
          simp [side,reached,bit]
        · simp [entry,ij]
      unfold act;rw [congrArg sumF (funext zeros),sum_const];simp
    · simp [side,ri,bit]
  unfold crossing dot at pos
  rw [congrArg sumF (funext pt),sum_const] at pos
  omega

#print axioms expansion
#print axioms crossing_pos
#print axioms connected

#print axioms energy
#print axioms rounded
end Ramsey552.LeaveCutEnergy
