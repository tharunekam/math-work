import DiameterSeparation
import OddDiameterIntervals
import Mathlib.Data.Nat.ModEq

namespace Erdos132.DiameterFrame
open Erdos132.CircleChordProgressions renaming sq → chordNormSq

def wrap (n : Nat) (pn : 0<n) (a : Nat) : Fin n := ⟨a%n,Nat.mod_lt _ pn⟩

theorem consecutive_different {n : Nat} (pn : 0<n) {a b : Nat} (ab : a<b) (width : b<a+n) :
    wrap n pn a≠wrap n pn b := by
  intro equal
  have h : a ≡ b [MOD n] := congrArg Fin.val equal
  have hd := (Nat.modEq_iff_dvd' ab.le).mp h
  have lower := Nat.le_of_dvd (show 0<b-a by omega) hd
  omega

private theorem one_wrap {n q : Nat} (lower : n≤q) (upper : q<2*n) : q%n=q-n := by
  rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt (show q-n<n by omega)]

theorem consecutive_cyclic {n : Nat} (pn : 0<n) {a b c : Nat} (ab : a<b) (bc : b<c)
    (width : c<a+n) : cyclic (wrap n pn a) (wrap n pn b) (wrap n pn c) := by
  let u:=a%n
  let x:=b-a
  let y:=c-a
  have hu : u<n := Nat.mod_lt _ pn
  have xy : 0<x ∧ x<y ∧ y<n := by dsimp [x,y]; omega
  have hb : b%n=(u+x)%n := by rw [Nat.mod_add_mod];congr 1; dsimp [x];omega
  have hc : c%n=(u+y)%n := by rw [Nat.mod_add_mod];congr 1; dsimp [y];omega
  change (a%n<b%n ∧ b%n<c%n) ∨ (b%n<c%n ∧ c%n<a%n) ∨ (c%n<a%n ∧ a%n<b%n)
  rw [hb,hc]
  change (u<(u+x)%n ∧ (u+x)%n<(u+y)%n) ∨
    ((u+x)%n<(u+y)%n ∧ (u+y)%n<u) ∨ ((u+y)%n<u ∧ u<(u+x)%n)
  by_cases last : u+y<n
  · rw [Nat.mod_eq_of_lt last,Nat.mod_eq_of_lt (show u+x<n by omega)]
    omega
  · rw [one_wrap (show n≤u+y by omega) (show u+y<2*n by omega)]
    by_cases first : u+x<n
    · rw [Nat.mod_eq_of_lt first]
      omega
    · rw [one_wrap (show n≤u+x by omega) (show u+x<2*n by omega)]
      omega

def arcEdge {k : Nat} (p : Fin (2*k+1) → ℂ) (D : ℝ) (a b : Nat) : Prop :=
  chordNormSq (p (wrap _ (by omega) a)-p (wrap _ (by omega) b))=D

theorem physical_separate {k : Nat} (p : Fin (2*k+1) → ℂ) (inj : Function.Injective p) (D : ℝ)
    (bound : ∀ i j,chordNormSq (p i-p j)≤D)
    (orient : ∀ i j l,cyclic i j l → Endpoint p D i → Endpoint p D j → Endpoint p D l →
      0<det (p j-p i) (p l-p i)) : Erdos132.OddDiameterIntervals.Separate k (arcEdge p D) := by
  intro a b c d ab bc cd width e f
  let N:=2*k+1
  have pos : 0<N := by dsimp [N];omega
  have distinct (x y : Nat) (xy : x<y) (w : y<x+N) :
      wrap N pos x≠wrap N pos y := consecutive_different pos xy w
  have within : d<a+N := width
  have et := (sq_swap _ _).trans e
  have ft := (sq_swap _ _).trans f
  exact no_same_arc p inj D bound orient (distinct a b ab (by omega))
    (distinct a c (by omega) (by omega)).symm (distinct b c bc (by omega)).symm
    (distinct a d (by omega) within).symm (distinct b d (by omega) (by omega)).symm et ft
    (consecutive_cyclic pos ab bc (by omega)) (consecutive_cyclic pos ab (by omega) within)

def HitsAnyHalf {k : Nat} (p : Fin (2*k+1) → ℂ) (D : ℝ) : Prop :=
  ∀ T : Finset (Fin (2*k+1)), T.card=k+1 →
    ∃i∈T,∃j∈T,i≠j ∧ chordNormSq (p i-p j)=D

theorem hits_consecutive {k : Nat} (p : Fin (2*k+1) → ℂ) (D : ℝ) (h : HitsAnyHalf p D) :
    Erdos132.OddDiameterIntervals.Hits k (arcEdge p D) := by
  intro s
  let N:=2*k+1
  have pos : 0<N := by dsimp [N];omega
  let positions : Fin (k+1) ↪ Fin N := {
    toFun:=fun t=>wrap N pos (s+t.val)
    inj':=by
      intro i j equal
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt|eq|lt
      · exact False.elim ((consecutive_different pos (show s+i.val<s+j.val by omega)
          (show s+j.val<s+i.val+N by dsimp [N];omega)) equal)
      · exact eq
      · exact False.elim ((consecutive_different pos (show s+j.val<s+i.val by omega)
          (show s+i.val<s+j.val+N by dsimp [N];omega)) equal.symm) }
  let T:=Finset.univ.map positions
  have card : T.card=k+1 := by simp [T]
  obtain ⟨i,hi,j,hj,ne,length⟩:=h T card
  obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hi
  obtain ⟨b,_,rfl⟩:=Finset.mem_map.mp hj
  rcases lt_trichotomy a.val b.val with lt|eq|lt
  · exact ⟨s+a.val,s+b.val,by omega,by omega,by omega,length⟩
  · exact False.elim (ne (congrArg positions (Fin.ext eq)))
  · exact ⟨s+b.val,s+a.val,by omega,by omega,by omega,(sq_swap _ _).trans length⟩

/-- For arbitrary odd cardinality, the actual diameter edges are exactly all
steps k and k+1 if every k+1 sites contain a diameter. -/
theorem odd_cycle_from_half {k : Nat} (p : Fin (2*k+1) → ℂ)
    (inj : Function.Injective p) (D : ℝ) (bound : ∀ i j,chordNormSq (p i-p j)≤D)
    (orient : ∀ i j l,cyclic i j l → Endpoint p D i → Endpoint p D j → Endpoint p D l →
      0<det (p j-p i) (p l-p i)) (hit : HitsAnyHalf p D)
    {a b : Nat} (ab : a<b) (oneTurn : b<a+(2*k+1)) :
    arcEdge p D a b ↔ b=a+k ∨ b=a+k+1 := by
  apply Erdos132.OddDiameterIntervals.characterized (physical_separate p inj D bound orient)
    (hits_consecutive p D hit) _ ab oneTurn
  intro i j _ _
  have same : wrap (2*k+1) (by omega) (i+(2*k+1))=wrap (2*k+1) (by omega) i := by
    apply Fin.ext
    simp [wrap]
  unfold arcEdge
  rw [same,sq_swap (p (wrap (2*k+1) (by omega) i)) (p (wrap (2*k+1) (by omega) j))]

end Erdos132.DiameterFrame
#print axioms Erdos132.DiameterFrame.consecutive_cyclic
#print axioms Erdos132.DiameterFrame.physical_separate
#print axioms Erdos132.DiameterFrame.hits_consecutive
#print axioms Erdos132.DiameterFrame.odd_cycle_from_half
