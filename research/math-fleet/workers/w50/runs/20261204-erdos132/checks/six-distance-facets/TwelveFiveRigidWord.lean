import TwelveFiveFullWord
import CappedWordTransfer

namespace Erdos132.TwelveFiveMeasurement

open Finset
open Erdos132.ReflectedPattern (colour digit)
open Erdos132.PackedSubword (accepts entry singles pairs singles_spec pairs_spec)
open Erdos132.TwelveFiveTables (Evidence Certified target terminal)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CappedSmallParents (RealizedWord)
open Erdos132.DirectSixNormalization (Drawing)
open Erdos132.SixPinMeasurements (SplitPalette)
open Erdos132.PinReducer (Model)
private noncomputable def permutation {n code : Nat}
    (fits : singles n (fun i=>decide (entry code i<n))=true)
    (inject : pairs n (fun i j=>decide (entry code i≠entry code j))=true) : Equiv.Perm (Fin n) := by
  let f:=fun i : Fin n=>(⟨entry code i.val,of_decide_eq_true (singles_spec fits i)⟩ : Fin n)
  have distinct : Function.Injective f := by
    intro i j eq
    have old : entry code i=entry code j := congrArg Fin.val eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (of_decide_eq_true (pairs_spec inject lt) old)
    · exact same
    · exact False.elim (of_decide_eq_true (pairs_spec inject gt) old.symm)
  exact Equiv.ofBijective f ⟨distinct,Finite.surjective_of_injective distinct⟩

private theorem colour_symm {n k x : Nat} [NeZero k] (i j : Fin n) :
    colour (k:=k) x i j=colour (k:=k) x j i := by
  simp only [colour,Erdos132.ReflectedPattern.digit,min_comm i.val j.val,max_comm i.val j.val]

/-- A full order-preserving-in-size inclusion carries actual permutations of
all hue names and all sites; both may be reused on subsequent stars. -/
theorem permute_of_accepts {n k x y ps cs : Nat} [NeZero k]
    (accepted : accepts n k n k x y ps cs=true) :
    ∃s : Equiv.Perm (Fin n),∃h : Equiv.Perm (Fin k),∀i j : Fin n,i≠j →
      colour (k:=k) x (s i) (s j)=h (colour (k:=k) y i j) := by
  obtain ⟨sb,sub⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨cb,sub⟩:=Bool.and_eq_true_iff.mp sub
  obtain ⟨sd,sub⟩:=Bool.and_eq_true_iff.mp sub
  obtain ⟨cd,edges⟩:=Bool.and_eq_true_iff.mp sub
  let s:=permutation sb sd
  let h:=permutation cb cd
  have forward (i j : Fin n) (lt : i<j) : colour (k:=k) x (s i) (s j)=h (colour (k:=k) y i j) := by
    apply Fin.ext
    exact of_decide_eq_true (pairs_spec edges lt)
  refine ⟨s,h,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact forward i j lt
  · rw [colour_symm (s i) (s j),colour_symm (x:=y) i j]
    exact forward j i gt


def literal : String := "001122330114133123012311332021230342100343201201101101101102120111"

private theorem literal_slot : ∀i j : Fin 12,i≠j →
    (colour (k:=5) target i j).val=Erdos132.CyclicSmallWords.hue literal i j := by decide

structure Root (w : Nat) where
  evidence : Evidence
  base : evidence.bank.base=w
  width : ∀i j : Fin 7,i<j → digit 7 w i j<4
  verified : Certified evidence
  membership : ∀s,s<78125 → Model 7 w s → s∈evidence.bank.stars

theorem normalize_actual {A B : Finset Plane} (inc : B⊆A) (number : A.card=12) (seven : B.card=7)
    (few : (spectrum B).card≤4) (pal : SplitPalette A B) {w : Nat} (d : Drawing 7 B pal.squared w)
    (root : Root w) :
    ∃model : RealizedWord A 12 literal,Function.Injective (fun c : Fin 5=>model.value c.val) := by
  classical
  obtain ⟨q,basePins,original⟩:=measurement_from_seven inc number seven pal d root.width
  let E:=root.evidence
  have formed : Form q E.bank.base := root.base.symm ▸ original
  have indices (j : Fin 5) : ∃i : Fin E.bank.stars.size,E.bank.stars[i]=code q j := by
    have small : code q j<78125:=Erdos132.SevenPinGeometry.encoded_small _
    have keep:=root.membership (code q j) small (single_model q original j)
    obtain ⟨k,bound,hit⟩:=Array.mem_iff_getElem.mp keep
    exact ⟨⟨k,bound⟩,hit⟩
  choose addr address using indices
  have apart:=unique q (basePins.symm ▸ seven) (basePins.symm ▸ few)
  have distinct : Function.Injective addr := by
    intro i j eq
    apply apart
    rw [←address i,←address j,eq]
  obtain ⟨e,sorted⟩:=Erdos132.PhysicalSixSpokes.sorted_labels (fun i=>(addr i).val)
    (fun _ _ h=>distinct (Fin.ext h))
  let index:=fun i=>addr (e i)
  have increasing : StrictMono index:=fun i j lt=>sorted lt
  have listed (i : Fin 5) : E.bank.stars[index i]=code q (e i):=address (e i)
  have seen:=reached q E root.verified formed e index increasing listed 5 (by decide)
  have physical:=full_physical q E.bank formed e index listed
  obtain ⟨ps,cs,accept⟩:=terminal E _ seen root.verified.complete root.verified.finalPassed
    root.verified.finalRejected physical
  obtain ⟨s,h,map⟩:=permute_of_accepts accept
  let e' : Fin 12 ↪ Fin 12:=⟨place e,place_inj e⟩
  let site:=(s.toEmbedding.trans e').trans q.site
  have used : (univ.map site : Finset Plane)=A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,_,rfl⟩:=mem_map.mp hz
      exact q.inside _
    · simp [number]
  have cover (z : Plane) : z∈A ↔ ∃i,site i=z := by
    rw [←used]
    simp
  let val:=fun c : Nat=>q.value (h (Fin.ofNat 5 c))
  have read (i j : Fin 12) (neq : i≠j) :
      colour (k:=5) (Erdos132.TwelveFiveTables.word E.bank (prefix q e index 5)) i j=
        q.label (place e i) (place e j) := by
    rcases lt_or_gt_of_ne neq with lt|gt
    · exact full_labels q E.bank formed e index listed i j lt
    · rw [colour_symm i j,q.symmetric (place e i) (place e j)]
      exact full_labels q E.bank formed e index listed j i gt
  have measured (i j : Fin 12) (neq : i≠j) :
      dist (site i) (site j)=val (Erdos132.CyclicSmallWords.hue literal i j) := by
    change dist (q.site (place e (s i))) (q.site (place e (s j)))=_
    rw [q.measured _ _ ((place_inj e).ne (s.injective.ne neq)),←read _ _ (s.injective.ne neq),map i j neq,←literal_slot i j neq]
    have cast (a : Fin 5) : Fin.ofNat 5 a.val=a:=Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [val,cast]
  refine ⟨⟨site,cover,val,measured⟩,?_⟩
  intro a b same
  apply h.injective
  apply q.value_injective
  have cast (c : Fin 5) : Fin.ofNat 5 c.val=c:=Fin.ext (Nat.mod_eq_of_lt c.isLt)
  simpa only [val,cast] using same

end Erdos132.TwelveFiveMeasurement
#print axioms Erdos132.TwelveFiveMeasurement.permute_of_accepts
#print axioms Erdos132.TwelveFiveMeasurement.normalize_actual
