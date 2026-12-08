import PackedWitness
import FleetResearch.W23.A401119.Subfield
namespace MathFleet.W104.Degree28Four
open MathFleet.W23.A401119 OMA.S_oeis_a401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 10000000

def linearResidues : List ℕ := [1,2,4,8]
def points : List ℕ := [0,1,2,3,4,5]
def inverseTable : List (ℕ × ℕ) := [(1,1),(2,9),(3,14),(4,13),(5,11),(6,7),(7,6)]
def checked (d : ℕ) : Bool :=
  decide (d<2^4) && rowCheck 4 3 4 d 1 points (fun a => (inverseTable.lookup a).getD 0)
theorem checks : linearResidues.all checked = true := by decide +kernel
theorem four_model : packedPow 4 3 2 5 (2^4)=2 := by decide +kernel

theorem lower_four {d : ℕ} (dmem : d∈linearResidues) : 6≤diffUnif 4 d := by
  have h := List.all_eq_true.mp checks d dmem
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  have card : 6 ≤ points.toFinset.card := by decide +kernel
  exact card.trans (canonical_lower_bound _ _ _ _ _ _ _ (by decide) h.1 four_model h.2)

theorem excludes_ambient {d : ℕ} (hd : d≠0) (h : diffUnif 28 d=4) : d%15∉linearResidues := by
  intro dmem
  have h0 : d%15≠0 := by
    intro hz
    rw [hz] at dmem
    exact (by decide : 0∉linearResidues) dmem
  have sub := diffUnif_subfield_mod_le (by decide : 4≠0) (by decide : 28≠0)
    (by decide : 4∣28) d hd h0
  change diffUnif 4 (d % 15) ≤ diffUnif 28 d at sub
  have low := lower_four dmem
  omega

#print axioms lower_four
#print axioms excludes_ambient
end MathFleet.W104.Degree28Four
