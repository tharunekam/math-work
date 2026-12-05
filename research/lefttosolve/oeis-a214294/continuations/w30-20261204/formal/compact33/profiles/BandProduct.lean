import BandRun
import UpperStage

set_option maxHeartbeats 150000


/-! Soundness of the exact-charge product of input and output cap-interface languages. -/
namespace CapDP.BandProduct
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.BitTransfer CapDP.PhysicalImage CapDP.SymbolicImage
open CapDP.BandChart CapDP.BandRun

def cost : List Letter → Nat
  | [] => 0
  | x::xs => x.holes.card+cost xs

def check (ic oc : Children) (h : Nat) : Nat → Nat → Nat → Nat → Carry → Nat → Bool
  | 0, _, src, dst, s, rem => decide (src≠1 ∨ s≠⟨0,0⟩ ∨ rem≠0 ∨ dst=1)
  | n+1, c, src, dst, s, rem =>
    if src=0 then true else
      (List.finRange 4).all fun p =>
        let a := ic src p
        if a=0 then true else
          (enumerate (columnTiles 33 h c)).all fun g =>
            if clear s g p then
              let f := filled s g p
              let fee := (unfilledRows h f).card
              if fee≤rem then check ic oc h n (c+1) a (oc dst (emittedDigit h f)) (takeStep s g) (rem-fee)
              else true
            else true

theorem inclusion (ic oc : Children) (dead : ∀ i, ic 0 i=0) {h c : Nat}
    {s z : Carry} {letters : List Letter} (run : Sweep h c s letters z) (stop : z=⟨0,0⟩)
    {src dst rem : Nat} (checked : check ic oc h letters.length c src dst s rem=true)
    (budget : rem=cost letters) (input : Reads ic src (letters.map Letter.input)) :
    Reads oc dst (letters.map Letter.output) := by
  induction run generalizing src dst rem with
  | done c s =>
    change decide (src≠1 ∨ s≠⟨0,0⟩ ∨ rem≠0 ∨ dst=1)=true at checked
    rcases of_decide_eq_true checked with h|h|h|h
    · exact (h input).elim
    · exact (h stop).elim
    · exact (h budget).elim
    · exact h
  | @step c s t z l ls edge rest ih =>
    by_cases empty : src=0
    · subst src
      exact (dead_rejects ic dead _ input).elim
    by_cases childEmpty : ic src l.input=0
    · change Reads ic (ic src l.input) (ls.map Letter.input) at input
      rw [childEmpty] at input
      exact (dead_rejects ic dead _ input).elim
    obtain ⟨g,member,allow,next,out,holes⟩ := edge.group_exists
    change rem=l.holes.card+cost ls at budget
    have enough : (unfilledRows h (filled s g l.input)).card≤rem := by rw [holes]; omega
    simp only [List.length_cons,check,if_neg empty] at checked
    have pOK := List.all_eq_true.mp checked l.input (List.mem_finRange _)
    simp only [if_neg childEmpty] at pOK
    have gOK := List.all_eq_true.mp pOK g member
    simp only [if_pos allow,if_pos enough,next,out,holes] at gOK
    exact ih stop gOK (by omega) input

def maskWord (F : Family) (k n c : Nat) : List PairDigit := sample (inputDigit F k) n c

theorem input_word (F : Family) (lo h n c : Nat) :
    (raster F lo h n c).map Letter.input=maskWord F lo n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem output_word (F : Family) (lo h n c : Nat) :
    (raster F lo h n c).map Letter.output=maskWord F (lo+h) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem raster_cost (F : Family) (lo h n c : Nat) :
    cost (raster F lo h n c)=∑ i ∈ Finset.range n, (layerRows F lo h (c+i)).card := by
  induction n generalizing c with
  | zero => simp [raster,cost]
  | succ n ih =>
    change (layerRows F lo h c).card+cost (raster F lo h n (c+1))=_
    rw [ih (c+1),Finset.sum_range_succ']
    have shift : (fun j => (layerRows F lo h (c+(j+1))).card) =
        (fun j => (layerRows F lo h (c+1+j)).card) := by
      funext i
      rw [show c+(i+1)=c+1+i by omega]
    rw [shift,Nat.add_zero,Nat.add_comm]

def points (F : Family) (lo h c : Nat) : Tile := (layerRows F lo h c).image (fun r => (lo+r,c))

theorem mem_points (F : Family) (lo h r c j : Nat) :
    (r,j)∈points F lo h c ↔ (r,j)∈CapDP.UpperChart.bandHoles F lo (lo+h) ∧ c=j := by
  constructor
  · intro hit
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hit
    have er : lo+u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    obtain ⟨br,hole⟩ := Finset.mem_filter.mp hu
    have row := Finset.mem_range.mp br
    refine ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,ec⟩
    · simpa only [er,ec] using hole
    · change lo≤r ∧ r<lo+h
      omega
  · rintro ⟨hit,rfl⟩
    obtain ⟨hole,hr⟩ := Finset.mem_filter.mp hit
    change lo≤r ∧ r<lo+h at hr
    have undo : lo+(r-lo)=r := by omega
    refine Finset.mem_image.mpr ⟨r-lo,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change (lo+(r-lo),c)∈holes 33 F
      rwa [undo]
    · change (lo+(r-lo),c)=(r,c)
      rw [undo]

theorem band_cost (F : Family) (lo h : Nat) :
    cost (raster F lo h 33 0)=(CapDP.UpperChart.bandHoles F lo (lo+h)).card := by
  have byCol : (Finset.range 33).biUnion (points F lo h)=CapDP.UpperChart.bandHoles F lo (lo+h) := by
    ext p
    obtain ⟨r,c⟩ := p
    constructor
    · intro hit
      obtain ⟨j,_,part⟩ := Finset.mem_biUnion.mp hit
      exact ((mem_points ..).mp part).1
    · intro hit
      have cb := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hit).1).1).2
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr cb,(mem_points ..).mpr ⟨hit,rfl⟩⟩
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (points F lo h) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,k⟩ a b
    exact ne (((mem_points ..).mp a).2.trans ((mem_points ..).mp b).2.symm)
  rw [raster_cost,←byCol,Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  symm
  change ((layerRows F lo h c).image (fun r => (lo+r,c))).card=(layerRows F lo h (0+c)).card
  rw [Nat.zero_add]
  apply Finset.card_image_of_injective
  intro a b eq
  have hrow : lo+a=lo+b := congrArg Prod.fst eq
  omega

theorem physical_inclusion {F : Family} (valid : IsPacking 33 F) (lo h : Nat) (inside : lo+h≤31)
    (ic oc : Children) (dead : ∀ i, ic 0 i=0) (src dst rem : Nat)
    (pass : check ic oc h 33 0 src dst ⟨0,0⟩ rem=true)
    (ledger : rem=(CapDP.UpperChart.bandHoles F lo (lo+h)).card)
    (input : Reads ic src (maskWord F lo 33 0)) : Reads oc dst (maskWord F (lo+h) 33 0) := by
  have run := registered_band_sweep valid lo h inside
  have n : (raster F lo h 33 0).length=33 := by
    have aux (m c : Nat) : (raster F lo h m c).length=m := by
      induction m generalizing c with
      | zero => rfl
      | succ m ih => simp only [raster,List.length_cons,ih]
    exact aux 33 0
  have cert : check ic oc h (raster F lo h 33 0).length 0 src dst ⟨0,0⟩ rem=true := by rwa [n]
  rw [←input_word F lo h 33 0] at input
  rw [←output_word F lo h 33 0]
  exact inclusion ic oc dead run rfl cert (ledger.trans (band_cost F lo h).symm) input

end CapDP.BandProduct
