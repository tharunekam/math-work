prelude
import RamseyCloneWeights

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77Pivot (Cap)

def SafeLift (n k : Nat) (G : Table) (p d : Mask) (c : Bool) :=
  ∀s,available n p s → Monochrome (n+n) (cloned n G d) c s → size (n+n) s≤k+1

/-- Removing Q covers every c-colored edge which fails to sit in a
clique of size k; Q may include vertices not selected for cloning. -/
def covers_unsaturated (n k : Nat) (G : Table) (c : Bool) (Q : Mask) :=
  ∀i,i<n → ∀j,j<i → G i j=c → Q i=false → Q j=false →
    ∃e : Mask,size n e=k ∧ Monochrome n G c e ∧ e i=true ∧ e j=true

def outside (a q : Mask) (i : Nat) := a i && !q i

private theorem card_except (n : Nat) (a q : Mask) : size n a ≤ size n (outside a q)+size n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    cases h:a n <;> cases k:q n <;> simp only [size] <;> simp [outside,h,k] <;> omega

private theorem partition_size (n : Nat) (p d : Mask) :
    size n p=size n (selection p d true)+size n (selection p d false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h:p n <;> cases k:d n <;> simp only [size] <;> simp [selection,h,k] <;> omega

private theorem pair_count (n : Nat) (s : Mask) (i j : Nat) (hi:i<n) (hj:j<i)
    (si:s i=true) (sj:s j=true) : 2≤size n s := by
  have one (m : Nat) (a : Nat) (ha:a<m) (sel:s a=true) : 1≤size m s := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases eq:a=m
      · subst a; rw [size,if_pos sel]; omega
      · have z:=ih (by omega); rw [size]; omega
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i; have z:=one n j hj sj; rw [size,if_pos si]; omega
    · have z:=ih (by omega); rw [size]; omega

theorem selected_outside_opposite (n k : Nat) (G : Table) (p d Q : Mask) (c : Bool)
    (cover : covers_unsaturated n k G c Q) (safe : SafeLift n k G p d c) :
    Monochrome n G (!c) (outside (selection p d c) Q) := by
  have weighted:=(clone_cap_iff_weighted n (k+1) G p d c).mp safe
  intro i hi j hj si sj
  have split (v : Nat) (hv:outside (selection p d c) Q v=true) :
      selection p d c v=true ∧ Q v=false := by
    cases ha:selection p d c v <;> cases hq:Q v <;> simp_all [outside]
  obtain ⟨a,x⟩:=split i si
  obtain ⟨b,y⟩:=split j sj
  by_cases color:G i j=c
  · obtain ⟨e,sz,mono,ei,ej⟩:=cover i hi j hj color x y
    have bound:=weighted e mono
    rw [sz] at bound
    have count:=pair_count n (boosted e p d c) i j hi hj
      (by simp [boosted,ei,a]) (by simp [boosted,ej,b])
    omega
  · cases h:G i j <;> cases c <;> simp_all

/-- A cover of the exceptional red/blue edges bounds the number of
additional vertices of every twin lift which raises each cap by one. -/
theorem gain_le_caps_and_covers (n r b : Nat) (G : Table) (p d R B : Mask)
    (red : Cap n G true r) (blue : Cap n G false b)
    (Rc : covers_unsaturated n r G true R) (Bc : covers_unsaturated n b G false B)
    (Rs : SafeLift n r G p d true) (Bs : SafeLift n b G p d false) :
    size n p≤r+b+size n R+size n B := by
  have a:=blue _ (selected_outside_opposite n r G p d R true Rc Rs)
  have bnd:=red _ (selected_outside_opposite n b G p d B false Bc Bs)
  have x:=card_except n (selection p d true) R
  have y:=card_except n (selection p d false) B
  rw [partition_size n p d]; omega

theorem safe_iff_opposite (n k : Nat) (G : Table) (p d : Mask) (c : Bool)
    (old : Cap n G c k) (sat : edge_saturated n k G c) :
    SafeLift n k G p d c ↔ Monochrome n G (!c) (selection p d c) := by
  refine ⟨saturation_forces_opposite n k G p d c sat,?_⟩
  intro opp s av mono
  have le:=opposite_clones_gain_one n G d s (selection p d c) c mono opp (by
    intro i hi twice eq
    have snd:s (n+i)=true:=by
      cases a:s i <;> cases b:s (n+i) <;> simp_all [repeated]
    have en:=av i hi snd
    simp [selection,en,eq])
  have oldBound:=old _ (projected_clique n G d s c mono)
  omega

theorem saturated_gain (n r b : Nat) (G : Table) (p d : Mask)
    (red : Cap n G true r) (blue : Cap n G false b)
    (R : edge_saturated n r G true) (B : edge_saturated n b G false)
    (Rs : SafeLift n r G p d true) (Bs : SafeLift n b G p d false) :
    size n p≤r+b := by
  have a:=blue _ ((safe_iff_opposite n r G p d true red R).mp Rs)
  have z:=red _ ((safe_iff_opposite n b G p d false blue B).mp Bs)
  rw [partition_size n p d]; omega

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.selected_outside_opposite
#print axioms Erdos77CloneBarrier.gain_le_caps_and_covers
#print axioms Erdos77CloneBarrier.safe_iff_opposite
#print axioms Erdos77CloneBarrier.saturated_gain
