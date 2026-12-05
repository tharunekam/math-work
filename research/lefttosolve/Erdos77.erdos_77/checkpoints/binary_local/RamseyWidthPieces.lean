prelude
import RamseyWidthMoment

namespace Erdos77Modular

open Erdos77AdaptiveTwins (sumN Clique)

/-- Finite vertex domains below are generated from a singleton by
finite disjoint unions. The counting interface also admits other seeds. -/
structure Block where
  V : Type
  edge : V→V→Bool
  mass : (V→Bool)→Nat
  empty : mass (fun _ => false)=0
  bounded : ∀s,mass s≤mass (fun _ => true)

def order (B : Block) := B.mass (fun _ => true)

def Cap (B : Block) (c : Bool) (k : Nat) := ∀s,Clique B.edge c s → B.mass s≤k

private theorem bounded_peak (P : Nat→Prop) (z : P 0) (n : Nat) :
    ∃k,P k ∧ k≤n ∧ ∀j,j≤n → P j → j≤k := by
  induction n with
  | zero => exact ⟨0,z,Nat.le_refl _,fun _ h _ => h⟩
  | succ n ih =>
    by_cases top:P (n+1)
    · exact ⟨n+1,top,Nat.le_refl _,fun _ h _ => h⟩
    · obtain ⟨k,hk,le,best⟩:=ih
      refine ⟨k,hk,by omega,?_⟩
      intro j hj valid
      by_cases eq:j=n+1
      · exact (top (eq ▸ valid)).elim
      · exact best j (by omega) valid

private theorem has_peak (B : Block) (c : Bool) :
    ∃k,Cap B c k ∧ ∃s,Clique B.edge c s ∧ B.mass s=k := by
  let P : Nat→Prop:=fun k => ∃s,Clique B.edge c s ∧ B.mass s=k
  have z:P 0:=⟨fun _ => false,by intro _ _ _ h;contradiction,B.empty⟩
  obtain ⟨k,yes,_,best⟩:=bounded_peak P z (order B)
  exact ⟨k,fun s cl => best (B.mass s) (B.bounded s) ⟨s,cl,rfl⟩,yes⟩

noncomputable def maxSize (B : Block) (c : Bool) := Classical.choose (has_peak B c)

theorem max_cap (B : Block) (c : Bool) : Cap B c (maxSize B c) :=
  (Classical.choose_spec (has_peak B c)).1
theorem max_attained (B : Block) (c : Bool) : ∃s,Clique B.edge c s ∧ B.mass s=maxSize B c :=
  (Classical.choose_spec (has_peak B c)).2

def fnSum (n : Nat) (f : Fin n→Nat) := sumN n (fun i => if h:i<n then f ⟨i,h⟩ else 0)

private theorem sum_mono (n : Nat) (f g : Nat→Nat) (h : ∀i,i<n → f i≤g i) :
    sumN n f≤sumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem fnSum_mono {n : Nat} (f g : Fin n→Nat) (h : ∀i,f i≤g i) : fnSum n f≤fnSum n g := by
  apply sum_mono
  intro i hi
  simpa [hi] using h ⟨i,hi⟩

private theorem sum_zero (n : Nat) : sumN n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [sumN,Nat.add_zero] using ih

private theorem fn_zero (n : Nat) : fnSum n (fun _ => 0)=0 := by
  unfold fnSum
  simpa using sum_zero n

private theorem term_le (n : Nat) (f : Nat→Nat) (i : Nat) (hi:i<n) : f i≤sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i;rw [sumN];omega
    · have h:=ih (by omega);rw [sumN];omega

private theorem pair_le (n : Nat) (f : Nat→Nat) (i j : Nat) (hi:i<n) (hj:j<n) (ne:i≠j) :
    f i+f j≤sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases a:i=n
    · subst i;have h:=term_le n f j (by omega);omega
    · by_cases b:j=n
      · subst j;have h:=term_le n f i (by omega);omega
      · have z:=ih (by omega) (by omega);omega

private theorem fn_term {n : Nat} (f : Fin n→Nat) (i : Fin n) : f i≤fnSum n f := by
  unfold fnSum
  simpa only [dif_pos i.isLt] using term_le n (fun k => if h:k<n then f ⟨k,h⟩ else 0) i.val i.isLt

private theorem fn_pair {n : Nat} (f : Fin n→Nat) (i j : Fin n) (ne:i≠j) : f i+f j≤fnSum n f := by
  unfold fnSum
  simpa only [dif_pos i.isLt,dif_pos j.isLt] using pair_le n (fun k => if h:k<n then f ⟨k,h⟩ else 0)
    i.val j.val i.isLt j.isLt (fun h => ne (by cases i; cases j; cases h; rfl))

abbrev Part {n : Nat} (B : Fin n→Block) := (i : Fin n) × (B i).V

def joinEdge {n : Nat} (B : Fin n→Block) (H : Fin n→Fin n→Bool) (x y : Part B) :=
  if h:x.1=y.1 then (B y.1).edge (h ▸ x.2) y.2 else H x.1 y.1

def join (n : Nat) (B : Fin n→Block) (H : Fin n→Fin n→Bool) : Block where
  V := Part B
  edge := joinEdge B H
  mass := fun s => fnSum n (fun i => (B i).mass (fun v => s ⟨i,v⟩))
  empty := by
    have eq : (fun i => (B i).mass (fun _ => false))=(fun _ => 0) := funext (fun i => (B i).empty)
    rw [eq];exact fn_zero n
  bounded := fun s => fnSum_mono _ _ (fun i => (B i).bounded (fun v => s ⟨i,v⟩))

/-- Each monochromatic quotient clique lifts a maximum clique from
every participating child. This supplies actual numerical capacities. -/
theorem quotient_budget (n : Nat) (B : Fin n→Block) (H : Fin n→Fin n→Bool) (c : Bool)
    (A : Fin n→Bool) (mono : Clique H c A) :
    fnSum n (fun i => if A i then maxSize (B i) c else 0)≤maxSize (join n B H) c := by
  classical
  let S (i : Fin n) := Classical.choose (max_attained (B i) c)
  have sm (i : Fin n) : Clique (B i).edge c (S i) := (Classical.choose_spec (max_attained (B i) c)).1
  have sz (i : Fin n) : (B i).mass (S i)=maxSize (B i) c := (Classical.choose_spec (max_attained (B i) c)).2
  let p : Part B→Bool:=fun x => A x.1 && S x.1 x.2
  have both (i : Fin n) (v : (B i).V) (h : p ⟨i,v⟩=true) : A i=true ∧ S i v=true := by
    cases hi:A i <;> cases hv:S i v <;> simp_all [p]
  have cl:Clique (joinEdge B H) c p := by
    intro x y ne sx sy
    obtain ⟨i,u⟩:=x
    obtain ⟨j,v⟩:=y
    obtain ⟨ai,iu⟩:=both i u sx
    obtain ⟨aj,jv⟩:=both j v sy
    by_cases same:i=j
    · subst j
      have diff:u≠v:=fun h => ne (congrArg (fun w : (B i).V => (⟨i,w⟩ : Part B)) h)
      simpa [joinEdge] using sm i u v diff iu jv
    · simpa [joinEdge,same] using mono i j same ai aj
  have cap:=max_cap (join n B H) c p cl
  change fnSum n (fun i => (B i).mass (fun v => p ⟨i,v⟩))≤_ at cap
  exact Nat.le_trans (fnSum_mono _ _ (by
    intro i
    cases h:A i with
    | false => simp [p,h,(B i).empty]
    | true => simp [p,h,sz])) cap

theorem child_bound {n : Nat} (B : Fin n→Block) (H : Fin n→Fin n→Bool) (i : Fin n) (c : Bool) :
    maxSize (B i) c≤maxSize (join n B H) c := by
  let A : Fin n→Bool:=fun v => decide (v=i)
  have mono:Clique H c A:=by
    intro x y ne sx sy
    exact (ne ((of_decide_eq_true sx).trans (of_decide_eq_true sy).symm)).elim
  have h:=fn_term (fun j => if A j then maxSize (B j) c else 0) i
  have ai:A i=true:=decide_eq_true rfl
  rw [if_pos ai] at h
  exact Nat.le_trans h (quotient_budget n B H c A mono)

theorem pair_color_bound {n : Nat} (B : Fin n→Block) (H : Fin n→Fin n→Bool)
    (sym : ∀i j,H i j=H j i) (i j : Fin n) (ne:i≠j) :
    maxSize (B i) (H i j)+maxSize (B j) (H i j)≤maxSize (join n B H) (H i j) := by
  let A : Fin n→Bool:=fun v => decide (v=i ∨ v=j)
  have mono:Clique H (H i j) A:=by
    intro x y diff sx sy
    have xn:x=i ∨ x=j:=of_decide_eq_true sx
    have yn:y=i ∨ y=j:=of_decide_eq_true sy
    rcases xn with a|a <;> rcases yn with b|b
    · exact (diff (a.trans b.symm)).elim
    · rw [a,b]
    · rw [a,b];exact sym j i
    · exact (diff (a.trans b.symm)).elim
  have lower:=fn_pair (fun v => if A v then maxSize (B v) (H i j) else 0) i j ne
  have ai:A i=true:=decide_eq_true (Or.inl rfl)
  have aj:A j=true:=decide_eq_true (Or.inr rfl)
  rw [if_pos ai,if_pos aj] at lower
  exact Nat.le_trans lower (quotient_budget n B H (H i j) A mono)

end Erdos77Modular

#print axioms Erdos77Modular.max_attained
#print axioms Erdos77Modular.quotient_budget
#print axioms Erdos77Modular.child_bound
#print axioms Erdos77Modular.pair_color_bound
