import PhysicalPathRows
import PhysicalMatchingMinor
import PhysicalCertificateDecode
import PhysicalSeedOccurrence

namespace Erdos132.PhysicalTenGraph
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence Erdos132.PhysicalCensusLaws
open Erdos132.PhysicalCensusReadout Erdos132.MarkedSeedTemplates

def Four (E : V→V→Bool) := ∃S : List V,S.length≤4 ∧ ∀a b,E a b=true → a∈S ∧ b∈S

set_option maxHeartbeats 0 in
private theorem sizes : ∀i : Fin 11,catalogue[i.val]!.size=width i.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bounds : ∀n : Fin 11,∀i : Fin (width n.val),∀j : Fin n.val,
    (present n.val i.val)[j.val]!<2^n.val := by decide +kernel

def digit (i j : Nat) := (digits terminalCodes[i]! 4 10)[j]!

set_option maxHeartbeats 0 in
private theorem terminal : ∀i : Fin 52,
    let g := present 10 i.val
    let h := digit i.val 0
    let a := digit i.val 1
    let b := digit i.val 2
    let c := digit i.val 3
    h<10 ∧ a<10 ∧ b<10 ∧ c<10 ∧ a≠b ∧ a≠c ∧ b≠c ∧ b≠h ∧ c≠h ∧
      g[a]! = 2^h ∧ g[b]! = 2^h ∧ g[c]! = 2^h := by decide +kernel

/-- The negative identity minor excludes the matching case. A graph containing
a path seed advances through each certified extension and relabelling until
the terminal certificate forces a star. -/
theorem classify_of_path_rows (rows : PathRows) (E : V→V→Bool) (C : Laws E) : Star E ∨ Four E := by
  classical
  apply Classical.byContradiction
  intro absent
  have bad : (¬Star E) ∧ ¬Four E := ⟨fun h => absent (Or.inl h),fun h => absent (Or.inr h)⟩
  have seed := list_alternatives (fun i j => E i j=true)
    (fun a b h => (C.sym b a).trans h) (fun i => by simp [C.ir])
  have initial : PathSeed (fun a b => E a b=true) := Classical.byContradiction fun noPath => by
    rcases seed with path|matching|star|four
    · exact noPath path
    · exact PhysicalMatchingMinor.impossible E C noPath matching
    · exact bad.1 star
    · exact bad.2 four
  let B := fun (n : Nat) (g : Graph) => 5≤n ∧ n≤10 ∧ Occurs E n g
  apply rows.induction B
  · rintro n g w ⟨lo,hi,⟨L⟩⟩ ok
    obtain ⟨i,ii,h⟩ := PhysicalCertificateDecode.accepted C L (by omega) w ok
    rw [sizes ⟨n,by omega⟩] at ii
    exact ⟨i,ii,lo,hi,h⟩
  · rintro n i lo hi ii ⟨_,_,⟨L⟩⟩
    have bound (j : Nat) (jj : j<(present n i).size) : (present n i)[j]!<2^(present n i).size := by
      have dim := L.size
      rw [dim] at jj ⊢
      exact bounds ⟨n,by omega⟩ ⟨i,ii⟩ ⟨j,jj⟩
    obtain ⟨k,small,next⟩ := PhysicalGraphOccurrence.extendable C.sym C.ir (by omega) bound ⟨L⟩
    exact ⟨k,small,by omega,by omega,next⟩
  · rintro i ii ⟨_,_,⟨L⟩⟩
    obtain ⟨hh,aa,bb,cc,ab,ac,bc,bh,ch,ra,rb,rc⟩ := terminal ⟨i,ii⟩
    exact bad.1 (terminal_star C L _ _ _ _ hh aa bb cc ab ac bc bh ch ra rb rc)
  · obtain ⟨k,hk,occ⟩ := PhysicalSeedOccurrence.initial_path E C.sym C.ir initial
    exact ⟨k,hk,by decide,by decide,occ⟩

theorem classify_of_rows (rows : CertifiedRows) (E : V→V→Bool) (C : Laws E) : Star E ∨ Four E :=
  classify_of_path_rows ⟨rows.path,rows.extensions⟩ E C

end Erdos132.PhysicalTenGraph
#print axioms Erdos132.PhysicalTenGraph.classify_of_path_rows
#print axioms Erdos132.PhysicalTenGraph.classify_of_rows
