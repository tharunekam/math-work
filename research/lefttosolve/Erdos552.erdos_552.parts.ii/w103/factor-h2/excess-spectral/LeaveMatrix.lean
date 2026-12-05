import HostDegrees
import CyclicDegree

/-! The matrix of pairs having no common neighbor commutes with actual graph adjacency. -/
namespace Ramsey552.LeaveMatrix
open CutIncidence EdgePentagons RegularOrders HostDeletion

private theorem total_mono (n : Nat) (f g : Nat→Int) (h : ∀i<n, f i≤g i) :
    total n f≤total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [total];omega

private theorem total_congr (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i=g i) :
    total n f=total n g :=
  Int.le_antisymm (total_mono n f g (fun i hi => Int.le_of_eq (h i hi)))
    (total_mono n g f (fun i hi => Int.le_of_eq (h i hi).symm))

private theorem total_const (n : Nat) (z : Int) : total n (fun _ => z)=(n:Int)*z := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem total_add (n : Nat) (f g : Nat→Int) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

private theorem total_swap (n m : Nat) (f : Nat→Nat→Int) :
    total n (fun i => total m (f i))=total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total];rw [total_const];simp
  | succ n ih => simp only [total];rw [total_add,←ih]

private theorem sum_mono {n : Nat} {f g : Fin n→Int} (h : ∀i,f i≤g i) : sumF f≤sumF g := by
  apply total_mono
  intro i hi;simp only [dif_pos hi];exact h _

private theorem sum_const (n : Nat) (z : Int) : sumF (fun _ : Fin n => z)=(n:Int)*z := by
  unfold sumF
  rw [total_congr n _ (fun _ => z) (fun i hi => by simp [hi]),total_const]

theorem sum_add {n : Nat} (f g : Fin n→Int) :
    sumF (fun x=>f x+g x)=sumF f+sumF g := by
  unfold sumF;rw [←total_add];apply total_congr
  intro i hi;simp [hi]

private theorem sum_comm {s n : Nat} (f : Fin s→Fin n→Int) :
    sumF (fun i=>sumF (f i))=sumF (fun j=>sumF (fun i=>f i j)) := by
  let w := fun i j => if hi:i<s then if hj:j<n then f ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  calc
    _ = total s (fun i=>total n (w i)) := by
      apply total_congr;intro i hi;simp [hi,sumF,w]
    _ = _ := total_swap s n w
    _ = _ := by
      apply total_congr;intro j hj;simp [sumF,w,hj]

private theorem sum_scale {n : Nat} (c : Int) (f : Fin n → Int) :
    sumF (fun i => c*f i)=c*sumF f := by
  let F := fun i => if h:i<n then f ⟨i,h⟩ else 0
  have scaled (r : Nat) : total r (fun i=>c*F i)=c*total r F := by
    induction r with
    | zero => simp [total]
    | succ r ih => simp [total,ih,Int.mul_add]
  unfold sumF
  rw [←scaled]
  apply total_congr;intro i hi;simp [F,hi]

private theorem sum_sub {n : Nat} (f g : Fin n→Int) :
    sumF (fun i=>f i-g i)=sumF f-sumF g := by
  have h := sum_add (fun i=>f i-g i) g
  have id : (fun i=>f i-g i+g i)=f := by funext i;omega
  rw [id] at h;omega

private theorem total_marker (n a : Nat) (c : Int) :
    total n (fun i=>if i=a then c else 0)=if a<n then c else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases h:a<n <;> by_cases e:n=a <;> by_cases t:a<n+1 <;> simp [h,e,t] <;> omega

theorem marker {n : Nat} (j : Fin n) (c : Int) :
    sumF (fun i=>if i=j then c else 0)=c := by
  unfold sumF
  rw [total_congr n _ (fun i=>if i=j.val then c else 0) (by
    intro i hi;simp [hi,Fin.ext_iff]),total_marker,if_pos j.isLt]

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def mul {n : Nat} (a b : Mat n) (i j : Fin n) := sumF (fun v=>a i v*b v j)

private theorem assoc {n : Nat} (a b c : Mat n) (i j : Fin n) :
    mul a (mul b c) i j=mul (mul a b) c i j := by
  unfold mul
  simp only [←sum_scale]
  rw [sum_comm]
  congr 1
  funext v
  rw [Int.mul_comm _ (c v j),←sum_scale]
  congr 1
  funext u;grind

def Leave {n : Nat} (G : Graph (Fin n)) (i j : Fin n) : Prop :=
  i≠j ∧ ¬∃ z,G.adj i z ∧ G.adj j z

noncomputable def entry {n : Nat} (G : Graph (Fin n)) (i j : Fin n) : Int := by
  classical exact if Leave G i j then 1 else 0

theorem leave_sym {n : Nat} (G : Graph (Fin n)) (i j : Fin n) :
    Leave G i j ↔ Leave G j i := by
  unfold Leave
  constructor <;> rintro ⟨ne,h⟩ <;> refine ⟨Ne.symm ne,?_⟩ <;>
    rintro ⟨x,a,b⟩ <;> exact h ⟨x,b,a⟩

private theorem adj_sym {n : Nat} (G : Graph (Fin n)) (i j : Fin n) :
    inc G i j=inc G j i := by
  unfold inc;by_cases e:G.adj i j
  · simp [e,G.symm e]
  · have ne : ¬G.adj j i := fun z=>e (G.symm z)
    rw [if_neg e,if_neg ne]

private theorem square_diag {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (i : Fin n) :
    mul (inc G) (inc G) i i=k := by
  rw [←HostDegrees.degree_fin G reg i]
  unfold mul nbr
  congr 1;funext j
  rw [←adj_sym G i j]
  unfold inc;simp only [id_eq];split <;> simp

private theorem square_off {n : Nat} (G : Graph (Fin n)) (i j : Fin n) (ne : i≠j) :
    mul (inc G) (inc G) i j + entry G i j=1 := by
  classical
  unfold mul entry
  by_cases existsCommon : ∃z,G.adj i z ∧ G.adj j z
  · obtain ⟨w,iw,jw⟩ := existsCommon
    have unique (v : Fin n) : (G.adj i v ∧ G.adj j v) ↔ v=w :=
      ⟨fun h=>G.unique ne h.1 h.2 iw jw,fun eq=>eq ▸ ⟨iw,jw⟩⟩
    have rel : ¬Leave G i j := fun no=>no.2 ⟨w,iw,jw⟩
    have eq : (fun v=>inc G i v*inc G v j)=(fun v=>if v=w then 1 else 0) := by
      funext v;rw [adj_sym G v j];unfold inc
      by_cases a:G.adj i v <;> by_cases b:G.adj j v <;>
        by_cases same:v=w <;> simp_all
      exact same ((unique v).mp ⟨a,b⟩)
    rw [eq,marker,if_neg rel];decide
  · have rel : Leave G i j := ⟨ne,existsCommon⟩
    have eq : (fun v=>inc G i v*inc G v j)=(fun _=>0) := by
      funext v;rw [adj_sym G v j];unfold inc
      by_cases a:G.adj i v <;> by_cases b:G.adj j v <;> simp [a,b]
      exact (existsCommon ⟨v,a,b⟩).elim
    rw [eq,sum_const,if_pos rel];simp

theorem identity {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (i j : Fin n) :
    mul (inc G) (inc G) i j + entry G i j = 1+(if i=j then (k:Int)-1 else 0) := by
  by_cases h:i=j
  · subst j;rw [square_diag G reg];simp [entry,Leave];omega
  · simp only [if_neg h,Int.add_zero];exact square_off G _ _ h

private theorem remove_square {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (i j : Fin n) :
    mul (inc G) (entry G) i j=(k:Int)+inc G i j*((k:Int)-1)-
      mul (inc G) (mul (inc G) (inc G)) i j := by
  classical
  have diagonal (z : Fin n) : inc G i z * (if z=j then (k:Int)-1 else 0)=
      (if z=j then inc G i j*((k:Int)-1) else 0) := by by_cases e:z=j <;> simp [e]
  have term (z : Fin n) :
      inc G i z*entry G z j = inc G i z+
        (if z=j then inc G i j*((k:Int)-1) else 0)-inc G i z*mul (inc G) (inc G) z j := by
    have id := identity G reg z j
    have rep : entry G z j=1+(if z=j then (k:Int)-1 else 0)-mul (inc G) (inc G) z j := by omega
    rw [rep,Int.mul_sub,Int.mul_add,Int.mul_one,diagonal]
  unfold mul
  simp only [term,sum_sub,sum_add,marker]
  have uniform := HostDegrees.degree_fin G reg i
  change sumF (fun v=>inc G i v)=(k:Int) at uniform
  rw [uniform]
  rfl

private theorem transpose {n : Nat} (a b : Mat n) (asym : ∀i j,a i j=a j i)
    (bsym : ∀i j,b i j=b j i) (i j : Fin n) : mul a b i j=mul b a j i := by
  unfold mul;congr 1;funext z;rw [asym i z,bsym z j,Int.mul_comm]

/-- The zero-codegree graph commutes with adjacency for every regular
quadrilateral-free graph on a finite carrier. -/
theorem commute {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (i j : Fin n) :
    mul (inc G) (entry G) i j=mul (entry G) (inc G) i j := by
  have ps (u v : Fin n) : entry G u v=entry G v u := by unfold entry;rw [leave_sym G u v]
  have sqs := transpose (inc G) (inc G) (adj_sym G) (adj_sym G)
  have cube := transpose (inc G) (mul (inc G) (inc G)) (adj_sym G) sqs i j
  rw [←assoc] at cube
  rw [←transpose (inc G) (entry G) (adj_sym G) ps j i,remove_square G reg,remove_square G reg,
    adj_sym G i j,cube]

theorem sum_exchange {s n : Nat} (f : Fin s→Fin n→Int) :
    sumF (fun i=>sumF (f i))=sumF (fun j=>sumF (fun i=>f i j)) := sum_comm f

theorem sum_left_mul {n : Nat} (c : Int) (f : Fin n→Int) :
    sumF (fun i=>c*f i)=c*sumF f := sum_scale c f

theorem inc_symmetric {n : Nat} (G : Graph (Fin n)) (i j : Fin n) :
    inc G i j=inc G j i := adj_sym G i j

#print axioms identity
#print axioms commute
end Ramsey552.LeaveMatrix
