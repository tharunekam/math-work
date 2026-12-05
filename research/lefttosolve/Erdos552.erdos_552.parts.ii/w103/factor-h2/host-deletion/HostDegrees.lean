import HostDeletion

/-! Feed ordinary neighbor bijections for the host and its subgraph into the deletion bound. -/
namespace Ramsey552.HostDegrees
open EdgePentagons RegularOrders HostDeletion CutIncidence

private theorem congrTotal (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i=g i) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi =>h i (by omega)),h n (by omega)]

private theorem sum_constant (n : Nat) (c : Int) : sumF (fun _ : Fin n => c)=(n:Int)*c := by
  unfold sumF
  rw [congrTotal n _ (fun _=>c) (fun _ hi => by simp [hi])]
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem oneAt (n a : Nat) :
    total n (fun i => if i=a then (1:Int) else 0) = if a<n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases h : a<n <;> by_cases e : n=a <;> by_cases next : a<n+1 <;> simp [h,e,next] <;> omega

private theorem marker {n : Nat} (j : Fin n) : sumF (fun i => if i=j then (1:Int) else 0)=1 := by
  unfold sumF
  rw [congrTotal n _ (fun i=>if i=j.val then 1 else 0) (by
    intro i hi;simp [hi,Fin.ext_iff]),oneAt,if_pos j.isLt]

private theorem column {V : Type} [DecidableEq V] {g : Graph V} {k : Nat} {u : V} (f : Fin k → V)
    (inj : ∀i j, f i=f j → i=j) (onto : ∀v,g.adj u v ↔ ∃i,f i=v) (v : V) :
    inc g u v = sumF (fun i => if f i=v then (1:Int) else 0) := by
  classical
  by_cases yes : g.adj u v
  · obtain ⟨j,rfl⟩ := (onto v).mp yes
    have e (i : Fin k) : (f i=f j) ↔ i=j := ⟨inj _ _,congrArg f⟩
    simp [inc,yes,e,marker]
  · have absent (i : Fin k) : f i≠v := fun e => yes ((onto v).mpr ⟨i,e⟩)
    simp [inc,yes,absent,sum_constant]

private theorem commuting {s n : Nat} (f : Fin s→Fin n→Int) :
    sumF (fun i=>sumF (f i))=sumF (fun j=>sumF (fun i=>f i j)) := by
  let w := fun i j => if hi:i<s then if hj:j<n then f ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have addSum (l : Nat) (f g : Nat→Int) : total l (fun t=>f t+g t)=total l f+total l g := by
    induction l with
    | zero => simp [total]
    | succ l ih => simp only [total,ih];omega
  have zeroSum (l : Nat) : total l (fun _=>0)=0 := by
    induction l with | zero => rfl | succ l ih => simp [total,ih]
  have swap (i j : Nat) (B : Nat→Nat→Int) :
      total i (fun t=>total j (B t))=total j (fun h=>total i (fun t=>B t h)) := by
    induction i with
    | zero => simp only [total];rw [zeroSum]
    | succ i ih => simp only [total];rw [addSum,←ih]
  calc
    _ = total s (fun i=>total n (w i)) := by apply congrTotal;intro i hi;simp [hi,sumF,w]
    _ = _ := swap _ _ _
    _ = _ := by apply congrTotal;intro j hj;simp [sumF,w,hj]

private theorem splitSum {k : Nat} (f g : Fin k→Int) :
    sumF f+sumF g=sumF (fun i=>f i+g i) := by
  unfold sumF
  let F := fun i => if h:i<k then f ⟨i,h⟩ else 0
  let H := fun i => if h:i<k then g ⟨i,h⟩ else 0
  have calcEq (n : Nat) : total n F+total n H=total n (fun i=>F i+H i) := by
    induction n with
    | zero => simp [total]
    | succ n ih => simp only [total];omega
  rw [calcEq]
  apply congrTotal
  intro i hi;simp [F,H,hi]

theorem degree_fin {k n : Nat} (H : Graph (Fin n)) (reg : Degree H k) (u : Fin n) :
    nbr H u id=k := by
  classical
  obtain ⟨f,inj,onto⟩ := reg u
  unfold nbr
  simp only [id_eq,column f inj onto]
  rw [commuting]
  have one (i : Fin k) : sumF (fun y=>if f i=y then (1:Int) else 0)=1 := by
    simpa only [eq_comm] using marker (f i)
  simp [one,sum_constant]

theorem degree_sum {d s n : Nat} (G : Graph (Sum (Fin s) (Fin n))) (reg : Degree G d)
    (u : Sum (Fin s) (Fin n)) : nbr G u Sum.inl+nbr G u Sum.inr=d := by
  classical
  obtain ⟨f,inj,onto⟩ := reg u
  unfold nbr
  simp only [column f inj onto]
  rw [commuting,commuting (fun j : Fin n => fun i : Fin d =>
    if f i=Sum.inr j then (1:Int) else 0),splitSum]
  have one (i : Fin d) : sumF (fun y=>if f i=Sum.inl y then (1:Int) else 0)+
      sumF (fun y=>if f i=Sum.inr y then (1:Int) else 0)=1 := by
    cases e : f i with
    | inl v => simp only [Sum.inl.injEq,Sum.inl_ne_inr,if_false,sum_constant,Int.mul_zero,Int.add_zero]
               simpa only [eq_comm] using marker v
    | inr v => simp only [Sum.inr.injEq,Sum.inr_ne_inl,if_false,sum_constant,Int.mul_zero,Int.zero_add]
               simpa only [eq_comm] using marker v
  simp [one,sum_constant]

theorem affine_regular_deletion {p k r s n L : Nat} (G : Graph (Sum (Fin s) (Fin n)))
    (H : Graph (Fin n)) (pos : 0<n) (size : s+n=p*p) (gap : k+r+1=p)
    (regular : Degree G (k+r)) (factor : Degree H k)
    (sub : ∀{i j},H.adj i j → G.adj (.inr i) (.inr j))
    (sq : (2*r+3)*p≤L*L) (large : 2*(L+2)≤p) :
    s≤r*(p+2*(L+2)) := by
  have bound := affine_host_cap G H (p:Int) (r:Int) (L:Int) (by omega) (by omega) pos
    (by exact_mod_cast size)
    (fun x=>by have e:=degree_sum G regular x;omega) sub
    (fun i=>by have e:=degree_fin H factor i;omega)
    (by exact_mod_cast sq) (by exact_mod_cast large)
  exact_mod_cast bound

#print axioms degree_fin
#print axioms degree_sum
#print axioms affine_regular_deletion
end Ramsey552.HostDegrees
