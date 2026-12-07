import PhysicalCatalogueInduction
import PhysicalCertificateDecode
import PhysicalSeedOccurrence

namespace Erdos132.DyadicTenClassification
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence Erdos132.PhysicalCensusLaws
open Erdos132.PhysicalCensusReadout Erdos132.MarkedSeedTemplates

def Four (E : V→V→Bool) := ∃S : Finset V,S.card≤4 ∧ ∀a b,E a b=true → a∈S ∧ b∈S

set_option maxHeartbeats 0 in
private theorem sizes : ∀i : Fin 11,catalogue[i.val]!.size=width i.val := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bounds : ∀n : Fin 11,∀i : Fin (width n.val),∀j : Fin n.val,
    (present n.val i.val)[j.val]!<2^n.val := by decide

def digit (i j : Nat) := (digits terminalCodes[i]! 4 10)[j]!

set_option maxHeartbeats 0 in
private theorem terminal : ∀i : Fin 52,
    let g := present 10 i.val
    let h := digit i.val 0
    let a := digit i.val 1
    let b := digit i.val 2
    let c := digit i.val 3
    h<10 ∧ a<10 ∧ b<10 ∧ c<10 ∧ a≠b ∧ a≠c ∧ b≠c ∧ b≠h ∧ c≠h ∧
      g[a]! = 2^h ∧ g[b]! = 2^h ∧ g[c]! = 2^h := by decide

/-- The full induced-graph census, including both seed templates, every row
extension, each signed minor, all three frozen-anchor rejections, every
relabelled representative, and every terminal forcing certificate. -/
theorem classify (E : V→V→Bool) (C : Laws E) : Star E ∨ Four E := by
  classical
  by_contra! bad
  have seed := alternatives (fun i j => E i j=true)
    (fun a b h => (C.sym b a).trans h) (fun i => by simp [C.ir])
  have initial : PathSeed (fun a b => E a b=true) ∨ MatchingSeed (fun a b => E a b=true) := by
    rcases seed with path|matching|star|four
    · exact Or.inl path
    · exact Or.inr matching
    · exact (bad.1 star).elim
    · exact (bad.2 four).elim
  let B := fun (n : Nat) (g : Graph) => 5≤n ∧ n≤10 ∧ Occurs E n g
  apply Erdos132.PhysicalMinorCertificate.induction B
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
  · have init := PhysicalSeedOccurrence.initial E C.sym C.ir
      (by first | exact Or.inl path | exact Or.inr matching)
    rcases init with ⟨k,hk,h⟩|⟨k,hk,h⟩
    · exact Or.inl ⟨k,hk,by decide,by decide,h⟩
    · exact Or.inr ⟨k,hk,by decide,by decide,h⟩

theorem physical (X Y : V→Erdos132.PlanarGram.Plane) (E : V→V→Bool) (exponent : V→V→ℕ)
    (inj : Function.Injective X) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    {x h : ℝ} (nx : x≠0) (positive : 0<h) (different : h≠1)
    (palette : ∀i j,E i j=true→Erdos132.PlanarGram.sqDist (X i) (X j)=x*(4:ℝ)^exponent i j)
    (rule : ∀i j,Erdos132.PlanarGram.sqDist (Y i) (Y j)=
      if E i j then h*Erdos132.PlanarGram.sqDist (X i) (X j) else Erdos132.PlanarGram.sqDist (X i) (X j)) :
    Star E ∨ Four E := classify E (of_models X Y E exponent inj sym ir nx positive different palette rule)

end Erdos132.DyadicTenClassification
#print axioms Erdos132.DyadicTenClassification.classify
#print axioms Erdos132.DyadicTenClassification.physical
