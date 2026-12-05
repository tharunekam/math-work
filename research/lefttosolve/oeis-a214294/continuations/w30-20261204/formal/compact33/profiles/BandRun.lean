import BandChart
import BitTransfer

set_option maxHeartbeats 150000


/-! A packed, provenance-preserving sweep of an added two- or five-row band. -/
namespace CapDP.BandRun
open OMA.S_oeis_a214294 Packing33Pilot CapDP.GeometryTransfer CapDP.BitTransfer
open CapDP.PhysicalProjection CapDP.InterfaceProjection CapDP.PhysicalImage CapDP.SymbolicImage
open CapDP.BandChart

def inputRows (p : PairDigit) : Rows :=
  (Finset.range 2).filter (fun r => p.val.testBit r=true)

theorem encode_input (p : PairDigit) : encode (inputRows p)=p.val := by
  have check : ∀ d : PairDigit, encode (inputRows d)=d.val := by decide
  exact check p

theorem physical_input (F : Family) (lo c : Nat) :
    inputRows (inputDigit F lo c)=inherited F lo c := by
  apply Finset.ext
  intro r
  change r ∈ (Finset.range 2).filter (fun x => (inputDigit F lo c).val.testBit x=true) ↔
    r ∈ (Finset.range 2).filter (fun x => lo+x∈actualMask F lo c)
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hr : r<2
  · simp only [hr,true_and]
    have small : r=0 ∨ r=1 := by omega
    rcases small with rfl | rfl
    · rw [inputDigit,pair_low,decide_eq_true_eq,Nat.add_zero]
    · rw [inputDigit,pair_high,decide_eq_true_eq]
  · simp [hr]

def clear (s : Carry) (g : Bits) (p : PairDigit) : Prop :=
  (s.x &&& g.x)=0 ∧ (s.y &&& g.y)=0 ∧ ((s.x ||| g.x) &&& p.val)=0

instance (s : Carry) (g : Bits) (p : PairDigit) : Decidable (clear s g p) := by
  unfold clear
  infer_instance

def filled (s : Carry) (g : Bits) (p : PairDigit) : Nat := s.x ||| g.x ||| p.val

def unfilledRows (h full : Nat) : Rows :=
  (Finset.range h).filter (fun r => full.testBit r=false)

def emittedDigit (h full : Nat) : PairDigit :=
  pairBits (full.testBit h) (full.testBit (h+1))

theorem full_bits (s : Boundary) (g : CapDP.GeometryTransfer.Group) (p : PairDigit) :
    filled (packState s) (pack g) p=encode (full s g (inputRows p)) := by
  simp only [filled,full,packState,pack,encode_or,encode_input]

theorem actual_clear {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (bound : lo+h≤31) :
    clear (packState (state valid lo h c)) (pack (grp valid lo h c)) (inputDigit F lo c) := by
  obtain ⟨a,b,d⟩ := clears valid lo h c bound
  have loOK := (disjoint_iff_zero ..).mp a
  have hiOK := (disjoint_iff_zero ..).mp b
  have preOK := (disjoint_iff_zero ..).mp d
  rw [encode_or,←physical_input,encode_input] at preOK
  exact ⟨loOK,hiOK,preOK⟩

theorem vacant_bits (h : Nat) (set : Rows) : unfilledRows h (encode set)=Finset.range h \ set := by
  ext r
  have b := bit_encode set r
  simp only [unfilledRows,Finset.mem_filter,Finset.mem_sdiff]
  cases hbit : (encode set).testBit r <;> simp_all

theorem spill_bits (h : Nat) (set : Rows) : emittedDigit h (encode set)=outputDigit h set := by
  have atRow (r : Nat) : (encode set).testBit r=decide (r∈set) := by
    apply CapDP.PhysicalImage.bool_ext
    rw [bit_encode,decide_eq_true_eq]
  rw [emittedDigit,outputDigit,atRow,atRow]

structure Letter where
  input : PairDigit
  output : PairDigit
  holes : Rows

def observation (F : Family) (lo h c : Nat) : Letter :=
  ⟨inputDigit F lo c,inputDigit F (lo+h) c,layerRows F lo h c⟩

def raster (F : Family) (lo h : Nat) : Nat → Nat → List Letter
  | 0, _ => []
  | n+1, c => observation F lo h c :: raster F lo h n (c+1)

/-- A single selected column group with incoming inherited 2-bit digit.
The stored carry contains only tiles anchored in this added band. -/
structure Arc (h c : Nat) (s t : Carry) (l : Letter) : Prop where
  group_exists : ∃ g ∈ enumerate (columnTiles 33 h c), clear s g l.input ∧
    takeStep s g=t ∧ emittedDigit h (filled s g l.input)=l.output ∧
    unfilledRows h (filled s g l.input)=l.holes

theorem physical_arc {F : Family} (valid : IsPacking 33 F) (lo h c : Nat)
    (bound : lo+h≤31) (hc : c<33) :
    Arc h c (packState (state valid lo h c)) (packState (state valid lo h (c+1))) (observation F lo h c) := by
  constructor
  have pool := selected_mem (chosen_selection (chartValid valid lo) h c)
  have chosen := (enumerate_spec (columnTiles 33 h c) (pack (grp valid lo h c))).mpr
    ⟨grp valid lo h c,pool,rfl⟩
  refine ⟨_,chosen,actual_clear valid lo h c bound,?_,?_,?_⟩
  · rw [takeStep_refines,state_step]
  · change emittedDigit h (filled _ _ (inputDigit F lo c))=inputDigit F (lo+h) c
    rw [full_bits,physical_input,spill_bits,exact_spill valid lo h c bound]
  · change unfilledRows h (filled _ _ (inputDigit F lo c))=layerRows F lo h c
    rw [full_bits,physical_input,vacant_bits,exact_holes valid lo h c bound hc]

inductive Sweep (h : Nat) : Nat → Carry → List Letter → Carry → Prop
  | done (c : Nat) (s : Carry) : Sweep h c s [] s
  | step {c : Nat} {s t z : Carry} {l : Letter} {ls : List Letter}
      (edge : Arc h c s t l) (rest : Sweep h (c+1) t ls z) : Sweep h c s (l::ls) z

theorem physical_sweep {F : Family} (valid : IsPacking 33 F) (lo h n c : Nat)
    (bound : lo+h≤31) (within : c+n≤33) :
    Sweep h c (packState (state valid lo h c)) (raster F lo h n c) (packState (state valid lo h (c+n))) := by
  induction n generalizing c with
  | zero => exact Sweep.done _ _
  | succ n ih =>
    have rest := ih (c+1) (by omega)
    rw [show c+1+n=c+(n+1) by omega] at rest
    exact Sweep.step (physical_arc valid lo h c bound (by omega)) rest

theorem registered_band_sweep {F : Family} (valid : IsPacking 33 F) (lo h : Nat) (bound : lo+h≤31) :
    Sweep h 0 ⟨0,0⟩ (raster F lo h 33 0) ⟨0,0⟩ := by
  have run := physical_sweep valid lo h 33 0 bound (by decide)
  have start : state valid lo h 0=pending emptyGroup emptyGroup := by simp [state,lag,aged]
  have stop : state valid lo h 33=pending emptyGroup emptyGroup := by
    have a : aged (chartValid valid lo) h 33 2=emptyGroup := by
      simpa only [aged,if_pos (by decide : 2≤33)] using beyond_edge (chartValid valid lo) h 31 (by decide)
    have b : aged (chartValid valid lo) h 33 1=emptyGroup := by
      simpa only [aged,if_pos (by decide : 1≤33)] using beyond_edge (chartValid valid lo) h 32 (by decide)
    exact congrArg₂ pending a b
  have blank : packState (pending emptyGroup emptyGroup)=⟨0,0⟩ := by decide
  simpa only [Nat.zero_add,start,stop,blank] using run

theorem nine_two_five {F : Family} (valid : IsPacking 33 F) :
    Sweep 2 0 ⟨0,0⟩ (raster F 9 2 33 0) ⟨0,0⟩ ∧
      Sweep 5 0 ⟨0,0⟩ (raster F 11 5 33 0) ⟨0,0⟩ :=
  ⟨registered_band_sweep valid 9 2 (by decide),registered_band_sweep valid 11 5 (by decide)⟩

end CapDP.BandRun
