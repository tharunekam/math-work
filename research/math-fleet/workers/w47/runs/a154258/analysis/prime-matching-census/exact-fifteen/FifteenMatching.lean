module
prelude
public import MatchP144061
public import MatchP976009
public import MatchP976091
public import MatchP779659
public import MatchP976033
public import MatchP975899
public import MatchP929293
public import MatchP974891
public import MatchP962131
public import MatchP968173
public import MatchP955363
public import MatchP919229
public import MatchP833363
public import MatchP604001
public import MatchP1789

@[expose] public section
namespace A154258.PrimeMatching
def fifteen : List Representation := [⟨144061, 30, 2⟩, ⟨976009, 11, 3⟩, ⟨976091, 3, 4⟩, ⟨779659, 27, 5⟩, ⟨976033, 5, 6⟩, ⟨975899, 9, 7⟩, ⟨929293, 24, 8⟩, ⟨974891, 10, 9⟩, ⟨962131, 21, 10⟩, ⟨968173, 6, 11⟩, ⟨955363, 4, 12⟩, ⟨919229, 18, 13⟩, ⟨833363, 15, 14⟩, ⟨604001, 2, 15⟩, ⟨1789, 12, 16⟩]
def PrimeList : List Representation → Prop
  | [] => True
  | w::ws => PrimeFactorProperty w.prime ∧ PrimeList ws

theorem prime_mem {ws : List Representation} (pr : PrimeList ws) (w : Representation)
    (h : w ∈ ws) : PrimeFactorProperty w.prime := by
  induction ws with
  | nil => cases h
  | cons a tail ih =>
    obtain ⟨first,rest⟩ := pr
    rcases List.mem_cons.mp h with eq | mem
    · exact eq ▸ first
    · exact ih rest mem
theorem prime_fifteen : PrimeList fifteen := ⟨p144061, p976009, p976091, p779659, p976033, p975899, p929293, p974891, p962131, p968173, p955363, p919229, p833363, p604001, p1789, True.intro⟩
theorem fifteen_matching_976102 :
    fifteen.length=15 ∧ fifteen.Pairwise Disjoint ∧
    ∀ w ∈ fifteen, PrimeFactorProperty w.prime ∧ Arithmetic 976102 w := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  have checked : fifteen.all (arithmeticTest 976102)=true := by decide +kernel
  intro w hw
  refine ⟨prime_mem prime_fifteen w hw, ?_⟩
  unfold Arithmetic
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

#print axioms fifteen_matching_976102
end A154258.PrimeMatching
