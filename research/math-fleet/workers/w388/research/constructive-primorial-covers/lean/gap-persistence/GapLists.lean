prelude
import GapPersistence

namespace W388GapPersistence
open W388GapAdjacency

/-- Every listed difference in a strictly increasing list supplies its exact
    adjacent endpoints and a certificate excluding every interior list value. -/
theorem consecutive_witness (sites : List Nat) (sorted : sites.Pairwise (· < ·)) :
    ∀ d ∈ differences sites, ∃ a ∈ sites, ∃ b ∈ sites,
      a < b ∧ d=b-a ∧ ∀ c ∈ sites, a<c → c<b → False := by
  induction sites with
  | nil => simp [differences]
  | cons u us ih =>
    cases us with
    | nil => simp [differences]
    | cons v vs =>
      intro d hd
      have outer := List.pairwise_cons.mp sorted
      have inner := List.pairwise_cons.mp outer.2
      change d ∈ (v-u) :: differences (v::vs) at hd
      rcases List.mem_cons.mp hd with first | later
      · refine ⟨u,by simp,v,by simp,outer.1 v (List.Mem.head vs),first,?_⟩
        intro c hc huc hcv
        rcases List.mem_cons.mp hc with hu | hc
        · omega
        rcases List.mem_cons.mp hc with hv | hc
        · omega
        have above := inner.1 c hc
        omega
      · obtain ⟨a,ha,b,hb,ab,eq,nothing⟩ := ih outer.2 d later
        refine ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,ab,eq,?_⟩
        intro c hc hac hcb
        rcases List.mem_cons.mp hc with hu | hc
        · have below := outer.1 a ha
          omega
        · exact nothing c hc hac hcb

/-- Removing the Euler-coprimality notation, this identifies gap values in
    any exactly enumerated and sorted interval of reduced residues. -/
theorem gap_iff {m d : Nat} (sites : List Nat) (sorted : sites.Pairwise (· < ·))
    (entries : ∀ n, n ∈ sites ↔ n < m ∧ m.Coprime n) :
    d ∈ differences sites ↔ ∃ a b, IsGap m a b ∧ d=b-a := by
  constructor
  · intro hd
    obtain ⟨a,ha,b,hb,ab,eq,empty⟩ := consecutive_witness sites sorted d hd
    have ra := (entries a).mp ha
    have rb := (entries b).mp hb
    refine ⟨a,b,⟨ab,rb.1,ra.2,rb.2,?_⟩,eq⟩
    intro c ac cb unit
    exact empty c ((entries c).mpr ⟨Nat.lt_trans cb rb.1,unit⟩) ac cb
  · rintro ⟨a,b,⟨ab,bm,ma,mb,h⟩,rfl⟩
    apply realized_of_no_between sites (sorted.imp (fun aa => Nat.le_of_lt aa))
      ((entries a).mpr ⟨Nat.lt_trans ab bm,ma⟩) ((entries b).mpr ⟨bm,mb⟩) ab
    intro c hc ac cb
    exact h c ac cb ((entries c).mp hc).2

#print axioms consecutive_witness
#print axioms gap_iff

end W388GapPersistence
