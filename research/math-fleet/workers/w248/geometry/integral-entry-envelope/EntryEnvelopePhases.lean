prelude
import EntryEnvelopeCore

namespace MO515077.EntryEnvelope

set_option maxRecDepth 25000
set_option maxHeartbeats 25000000

private def low0 (i : Fin 1) : Pair := (#[⟨1,1⟩] : Array Pair)[i.val]!
private theorem low0_exact : ExactAt 0 low0 := by
  constructor
  · intro p hp
    change p=⟨1,1⟩ at hp
    subst p
    exact ⟨0,by decide⟩
  · exact (by decide : ∀ i : Fin 1, low0 i=⟨1,1⟩)

private def low1 (i : Fin 1) : Pair := (#[⟨2,1⟩] : Array Pair)[i.val]!
private theorem low1_exact : ExactAt 1 low1 :=
  advance low0 low1 low0_exact (by decide) (by decide)

private def low2 (i : Fin 2) : Pair := (#[⟨3,1⟩,⟨1,2⟩] : Array Pair)[i.val]!
private theorem low2_exact : ExactAt 2 low2 :=
  advance low1 low2 low1_exact (by decide) (by decide)

private def low3 (i : Fin 3) : Pair := (#[⟨4,1⟩,⟨3,2⟩,⟨1,3⟩] : Array Pair)[i.val]!
private theorem low3_exact : ExactAt 3 low3 :=
  advance low2 low3 low2_exact (by decide) (by decide)

private def low4 (i : Fin 3) : Pair := (#[⟨5,2⟩,⟨4,3⟩,⟨1,4⟩] : Array Pair)[i.val]!
private theorem low4_exact : ExactAt 4 low4 :=
  advance low3 low4 low3_exact (by decide) (by decide)

private def low5 (i : Fin 3) : Pair := (#[⟨7,3⟩,⟨5,4⟩,⟨2,5⟩] : Array Pair)[i.val]!
private theorem low5_exact : ExactAt 5 low5 :=
  advance low4 low5 low4_exact (by decide) (by decide)

private def low6 (i : Fin 4) : Pair := (#[⟨10,3⟩,⟨9,4⟩,⟨7,5⟩,⟨3,7⟩] : Array Pair)[i.val]!
private theorem low6_exact : ExactAt 6 low6 :=
  advance low5 low6 low5_exact (by decide) (by decide)

private def low7 (i : Fin 5) : Pair := (#[⟨13,4⟩,⟨12,5⟩,⟨10,7⟩,⟨4,9⟩,⟨3,10⟩] : Array Pair)[i.val]!
private theorem low7_exact : ExactAt 7 low7 :=
  advance low6 low7 low6_exact (by decide) (by decide)

private def low8 (i : Fin 4) : Pair := (#[⟨17,7⟩,⟨13,10⟩,⟨5,12⟩,⟨4,13⟩] : Array Pair)[i.val]!
private theorem low8_exact : ExactAt 8 low8 :=
  advance low7 low8 low7_exact (by decide) (by decide)

private def low9 (i : Fin 4) : Pair := (#[⟨24,7⟩,⟨23,10⟩,⟨17,13⟩,⟨7,17⟩] : Array Pair)[i.val]!
private theorem low9_exact : ExactAt 9 low9 :=
  advance low8 low9 low8_exact (by decide) (by decide)

private def low10 (i : Fin 5) : Pair := (#[⟨33,10⟩,⟨30,13⟩,⟨24,17⟩,⟨10,23⟩,⟨7,24⟩] : Array Pair)[i.val]!
private theorem low10_exact : ExactAt 10 low10 :=
  advance low9 low10 low9_exact (by decide) (by decide)

private def low11 (i : Fin 6) : Pair := (#[⟨43,13⟩,⟨41,17⟩,⟨33,23⟩,⟨31,24⟩,⟨13,30⟩,⟨10,33⟩] : Array Pair)[i.val]!
private theorem low11_exact : ExactAt 11 low11 :=
  advance low10 low11 low10_exact (by decide) (by decide)

private def low12 (i : Fin 6) : Pair := (#[⟨58,17⟩,⟨56,23⟩,⟨55,24⟩,⟨43,33⟩,⟨17,41⟩,⟨13,43⟩] : Array Pair)[i.val]!
private theorem low12_exact : ExactAt 12 low12 :=
  advance low11 low12 low11_exact (by decide) (by decide)

private def low13 (i : Fin 7) : Pair := (#[⟨79,24⟩,⟨76,33⟩,⟨58,41⟩,⟨56,43⟩,⟨24,55⟩,⟨23,56⟩,⟨17,58⟩] : Array Pair)[i.val]!
private theorem low13_exact : ExactAt 13 low13 :=
  advance low12 low13 low12_exact (by decide) (by decide)

private def low14 (i : Fin 6) : Pair := (#[⟨109,33⟩,⟨99,43⟩,⟨79,56⟩,⟨75,58⟩,⟨33,76⟩,⟨24,79⟩] : Array Pair)[i.val]!
private theorem low14_exact : ExactAt 14 low14 :=
  advance low13 low14 low13_exact (by decide) (by decide)

private def low15 (i : Fin 7) : Pair := (#[⟨142,43⟩,⟨135,56⟩,⟨133,58⟩,⟨109,76⟩,⟨103,79⟩,⟨43,99⟩,⟨33,109⟩] : Array Pair)[i.val]!
private theorem low15_exact : ExactAt 15 low15 :=
  advance low14 low15 low14_exact (by decide) (by decide)

private def low16 (i : Fin 7) : Pair := (#[⟨191,58⟩,⟨185,76⟩,⟨182,79⟩,⟨142,109⟩,⟨58,133⟩,⟨56,135⟩,⟨43,142⟩] : Array Pair)[i.val]!
private theorem low16_exact : ExactAt 16 low16 :=
  advance low15 low16 low15_exact (by decide) (by decide)

private def low17 (i : Fin 7) : Pair := (#[⟨261,79⟩,⟨251,109⟩,⟨191,135⟩,⟨185,142⟩,⟨79,182⟩,⟨76,185⟩,⟨58,191⟩] : Array Pair)[i.val]!
private theorem low17_exact : ExactAt 17 low17 :=
  advance low16 low17 low16_exact (by decide) (by decide)

private def low18 (i : Fin 6) : Pair := (#[⟨360,109⟩,⟨327,142⟩,⟨261,185⟩,⟨249,191⟩,⟨109,251⟩,⟨79,261⟩] : Array Pair)[i.val]!
private theorem low18_exact : ExactAt 18 low18 :=
  advance low17 low18 low17_exact (by decide) (by decide)

private def low19 (i : Fin 7) : Pair := (#[⟨469,142⟩,⟨446,185⟩,⟨440,191⟩,⟨360,251⟩,⟨340,261⟩,⟨142,327⟩,⟨109,360⟩] : Array Pair)[i.val]!
private theorem low19_exact : ExactAt 19 low19 :=
  advance low18 low19 low18_exact (by decide) (by decide)

private def low20 (i : Fin 7) : Pair := (#[⟨631,191⟩,⟨611,251⟩,⟨601,261⟩,⟨469,360⟩,⟨191,440⟩,⟨185,446⟩,⟨142,469⟩] : Array Pair)[i.val]!
private theorem low20_exact : ExactAt 20 low20 :=
  advance low19 low20 low19_exact (by decide) (by decide)

def phase0 (i : Fin 7) : Slot := (#[⟨⟨631,191⟩,⟨2084,631⟩⟩,⟨⟨611,251⟩,⟨2018,829⟩⟩,⟨⟨601,261⟩,⟨1985,862⟩⟩,⟨⟨469,360⟩,⟨1549,1189⟩⟩,⟨⟨191,440⟩,⟨631,1453⟩⟩,⟨⟨185,446⟩,⟨611,1473⟩⟩,⟨⟨142,469⟩,⟨469,1549⟩⟩] : Array Slot)[i.val]!
def phase1 (i : Fin 7) : Slot := (#[⟨⟨862,261⟩,⟨2847,862⟩⟩,⟨⟨829,360⟩,⟨2738,1189⟩⟩,⟨⟨631,446⟩,⟨2084,1473⟩⟩,⟨⟨611,469⟩,⟨2018,1549⟩⟩,⟨⟨261,601⟩,⟨862,1985⟩⟩,⟨⟨251,611⟩,⟨829,2018⟩⟩,⟨⟨191,631⟩,⟨631,2084⟩⟩] : Array Slot)[i.val]!
def phase2 (i : Fin 6) : Slot := (#[⟨⟨1189,360⟩,⟨3927,1189⟩⟩,⟨⟨1080,469⟩,⟨3567,1549⟩⟩,⟨⟨862,611⟩,⟨2847,2018⟩⟩,⟨⟨822,631⟩,⟨2715,2084⟩⟩,⟨⟨360,829⟩,⟨1189,2738⟩⟩,⟨⟨261,862⟩,⟨862,2847⟩⟩] : Array Slot)[i.val]!
def phase3 (i : Fin 7) : Slot := (#[⟨⟨1549,469⟩,⟨5116,1549⟩⟩,⟨⟨1473,611⟩,⟨4865,2018⟩⟩,⟨⟨1453,631⟩,⟨4799,2084⟩⟩,⟨⟨1189,829⟩,⟨3927,2738⟩⟩,⟨⟨1123,862⟩,⟨3709,2847⟩⟩,⟨⟨469,1080⟩,⟨1549,3567⟩⟩,⟨⟨360,1189⟩,⟨1189,3927⟩⟩] : Array Slot)[i.val]!
private theorem trans0 {d : Nat} (t : Nat) (h : ExactAt d (fun i => value (phase0 i) t)) :
    ExactAt (d+1) (fun i => value (phase1 i) t) :=
  slot_advance phase0 phase1 t h (by decide) (by decide)

private theorem trans1 {d : Nat} (t : Nat) (h : ExactAt d (fun i => value (phase1 i) t)) :
    ExactAt (d+1) (fun i => value (phase2 i) t) :=
  slot_advance phase1 phase2 t h (by decide) (by decide)

private theorem trans2 {d : Nat} (t : Nat) (h : ExactAt d (fun i => value (phase2 i) t)) :
    ExactAt (d+1) (fun i => value (phase3 i) t) :=
  slot_advance phase2 phase3 t h (by decide) (by decide)

private theorem trans3 {d : Nat} (t : Nat) (h : ExactAt d (fun i => value (phase3 i) t)) :
    ExactAt (d+1) (fun i => value ((fun i => shift (phase0 i)) i) t) :=
  slot_advance phase3 (fun i => shift (phase0 i)) t h (by decide) (by decide)

theorem phase0_exact (t : Nat) : ExactAt (20+4*t) (fun i => value (phase0 i) t) := by
  induction t with
  | zero =>
    have h : low20 = (fun i => value (phase0 i) 0) := funext (by decide)
    rw [← h]
    exact low20_exact
  | succ t ih =>
    have z := trans3 t (trans2 t (trans1 t (trans0 t ih)))
    simp only [shift_value] at z
    have he : 20+4*(t+1) = 20+4*t+1+1+1+1 := by omega
    rw [he]
    exact z

theorem maximum_phase0 (t : Nat) : Maximum (20+4*t+0) (pell 631 2084 t) := by
  exact exact_max phase0 0 t (phase0_exact t) (by decide)
#print axioms maximum_phase0

theorem maximum_phase1 (t : Nat) : Maximum (20+4*t+1) (pell 862 2847 t) := by
  exact exact_max phase1 0 t (trans0 t (phase0_exact t)) (by decide)
#print axioms maximum_phase1

theorem maximum_phase2 (t : Nat) : Maximum (20+4*t+2) (pell 1189 3927 t) := by
  exact exact_max phase2 0 t (trans1 t (trans0 t (phase0_exact t))) (by decide)
#print axioms maximum_phase2

theorem maximum_phase3 (t : Nat) : Maximum (20+4*t+3) (pell 1549 5116 t) := by
  exact exact_max phase3 0 t (trans2 t (trans1 t (trans0 t (phase0_exact t)))) (by decide)
#print axioms maximum_phase3

#print axioms phase0_exact
end MO515077.EntryEnvelope
