module
prelude
public import RunnerUpSpacing
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.RunnerUpSpacing
open SunA154258.ConsecutiveShifts.LeastBases

theorem tight_residues (r s : Report) (hr : r∈reports) (hs : s∈reports)
    (b : Nat) (first : Fits r b) (second : Fits s (b+20)) :
    r.sampleIndex=1 ∧ s.sampleIndex=2 ∧ b%210=167 := by
  have table : reports.all (fun x => reports.all (fun y => x.residues.all (fun a =>
      decide ((a+20)%210 ∉ y.residues ∨ (x.sampleIndex=1 ∧ y.sampleIndex=2 ∧ a=167))))) = true := by
    decide +kernel
  have row := List.all_eq_true.mp (List.all_eq_true.mp table r hr) s hs
  have pair := of_decide_eq_true (List.all_eq_true.mp row _ (necessary r hr b first))
  rw [Nat.mod_add_mod] at pair
  exact pair.resolve_left (fun bad => bad (necessary s hs (b+20) second))

/-- The 28 unsuccessful candidates which survive trial division through 10,000. -/
def survivors : List Exclusion := [
  ⟨14018607287,12,26161⟩,
  ⟨16246928207,12,79579⟩,
  ⟨62024588597,12,206183⟩,
  ⟨78924714917,20,53441⟩,
  ⟨100905690857,0,80491⟩,
  ⟨103028601647,20,312863⟩,
  ⟨128787044357,6,135787⟩,
  ⟨161316535967,0,52903⟩,
  ⟨174632045657,6,33599⟩,
  ⟨190616236397,0,45121⟩,
  ⟨196149731567,12,352939⟩,
  ⟨201055305317,0,10973⟩,
  ⟨213286971407,6,360307⟩,
  ⟨227703154727,12,139661⟩,
  ⟨234776457887,0,20983⟩,
  ⟨236195356907,20,53077⟩,
  ⟨302666271977,0,15889⟩,
  ⟨312281598677,32,50651⟩,
  ⟨326351944967,12,57697⟩,
  ⟨354403045247,0,325459⟩,
  ⟨378724523687,0,308851⟩,
  ⟨425504475647,0,32653⟩,
  ⟨434833198127,0,202879⟩,
  ⟨440548132247,0,526501⟩,
  ⟨466628346617,6,13757⟩,
  ⟨470668568957,6,403547⟩,
  ⟨472368447137,0,170167⟩,
  ⟨473540455457,6,680297⟩
]

/-- All candidates whose bases are at most 10,000. -/
def smallCandidates : List Exclusion := [
  ⟨167,20,11⟩,
  ⟨377,0,13⟩,
  ⟨587,80,23⟩,
  ⟨797,6,11⟩,
  ⟨1007,0,19⟩,
  ⟨1217,26,11⟩,
  ⟨1427,80,11⟩,
  ⟨1637,6,31⟩,
  ⟨1847,6,17⟩,
  ⟨2057,0,11⟩,
  ⟨2267,12,43⟩,
  ⟨2477,6,13⟩,
  ⟨2687,60,41⟩,
  ⟨2897,26,37⟩,
  ⟨3107,0,13⟩,
  ⟨3317,0,31⟩,
  ⟨3527,26,11⟩,
  ⟨3737,0,37⟩,
  ⟨3947,6,59⟩,
  ⟨4157,6,23⟩,
  ⟨4367,0,11⟩,
  ⟨4577,0,23⟩,
  ⟨4787,20,11⟩,
  ⟨4997,0,19⟩,
  ⟨5207,0,41⟩,
  ⟨5417,6,11⟩,
  ⟨5627,0,17⟩,
  ⟨5837,0,13⟩,
  ⟨6047,12,73⟩,
  ⟨6257,26,61⟩,
  ⟨6467,0,29⟩,
  ⟨6677,0,11⟩,
  ⟨6887,0,71⟩,
  ⟨7097,0,47⟩,
  ⟨7307,6,71⟩,
  ⟨7517,26,19⟩,
  ⟨7727,6,11⟩,
  ⟨7937,6,13⟩,
  ⟨8147,6,31⟩,
  ⟨8357,0,61⟩,
  ⟨8567,0,13⟩,
  ⟨8777,0,67⟩,
  ⟨8987,0,11⟩,
  ⟨9197,0,17⟩,
  ⟨9407,0,23⟩,
  ⟨9617,0,59⟩,
  ⟨9827,0,31⟩
]

def pairOffsets := (reports.get ⟨1,by decide⟩).sample.offsets ++
  (reports.get ⟨2,by decide⟩).sample.offsets.map (fun d => 20+d)

theorem residuals_fail (v : Exclusion) (hv : v∈smallCandidates++survivors) :
    ¬ (Fits (reports.get ⟨1,by decide⟩) v.candidate ∧
       Fits (reports.get ⟨2,by decide⟩) (v.candidate+20)) := by
  have table : (smallCandidates++survivors).all (Exclusion.valid pairOffsets) = true := by decide +kernel
  have witness := List.all_eq_true.mp table v hv
  simp only [Exclusion.valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at witness
  obtain ⟨⟨⟨mem,lo⟩,lt⟩,zero⟩ := witness
  intro both
  rcases List.mem_append.mp mem with first | second
  · exact (both.1 v.offset first).2.2 v.divisor lo lt zero
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp second
    have prime := both.2 d hd
    have align : v.candidate+20+d = v.candidate+v.offset := by rw [Nat.add_assoc, eq]
    rw [align] at prime
    exact prime.2.2 v.divisor lo lt zero

#print axioms tight_residues
#print axioms residuals_fail
end SunA154258.ConsecutiveShifts.RunnerUpSpacing
