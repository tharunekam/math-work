import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace Erdos132.TenLocalMarkedSupport
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def StarOrFour (G : Finset (Finset α)) : Prop :=
  (∃ c, ∀ e∈G, c∈e) ∨ ∃ S : Finset α, S.card≤4 ∧ ∀e∈G, e⊆S

/-- Ten-site restrictions suffice, without having to preserve a particular
choice of star centre or of its four supporting sites across restrictions.
Three edges already refute a star. Joining two more edges uses at most ten
sites, enough to pin down a common support of size at most four. -/
theorem lift_ten (A : Finset α) (G : Finset (Finset α)) (enough : 10≤A.card)
    (edges : ∀e∈G, e.card=2) (inside : ∀e∈G, e⊆A)
    (tested : ∀T⊆A, T.card=10 → StarOrFour (G.filter (fun e => e⊆T))) : StarOrFour G := by
  classical
  by_cases star : ∃c, ∀e∈G,c∈e
  · exact Or.inl star
  right
  obtain empty|⟨g,hg⟩ := G.eq_empty_or_nonempty
  · exact ⟨∅,by simp,by simp [empty]⟩
  obtain ⟨a,b,ab,gab⟩ := Finset.card_eq_two.mp (edges g hg)
  have missing (c : α) : ∃ e∈G,c∉e := by
    by_contra! absent
    exact star ⟨c,absent⟩
  obtain ⟨p,ph,pa⟩ := missing a
  obtain ⟨q,qh,qb⟩ := missing b
  let U := (g∪p)∪q
  have gU : g⊆U := (Finset.subset_union_left : g⊆g∪p).trans Finset.subset_union_left
  have pU : p⊆U := (Finset.subset_union_right : p⊆g∪p).trans Finset.subset_union_left
  have qU : q⊆U := Finset.subset_union_right
  have UA : U⊆A := Finset.union_subset (Finset.union_subset (inside g hg) (inside p ph)) (inside q qh)
  have gcard := edges g hg
  have pcard := edges p ph
  have qcard := edges q qh
  have u₆ : U.card≤6 := by
    have m := Finset.card_union_le g p
    have n := Finset.card_union_le (g∪p) q
    change ((g∪p)∪q).card≤6
    omega
  have u₃ : 3≤U.card := by
    by_contra! small
    have eq : g=U := Finset.eq_of_subset_of_card_le gU (by omega)
    have pg : p⊆g := eq.symm ▸ pU
    have same : p=g := Finset.eq_of_subset_of_card_le pg (by omega)
    apply pa
    rw [same,gab]
    simp
  have cap (i : Finset α) (hi : i∈G) (j : Finset α) (hj : j∈G) :
      ((U∪i)∪j).card≤4 := by
    let W := (U∪i)∪j
    have WA : W⊆A := Finset.union_subset (Finset.union_subset UA (inside i hi)) (inside j hj)
    have W₁₀ : W.card≤10 := by
      have m := Finset.card_union_le U i
      have n := Finset.card_union_le (U∪i) j
      have ic := edges i hi
      have jc := edges j hj
      change ((U∪i)∪j).card≤10
      omega
    obtain ⟨T,WT,TA,t10⟩ := Finset.exists_subsuperset_card_eq WA W₁₀ enough
    have UW : U⊆W := (Finset.subset_union_left : U⊆U∪i).trans Finset.subset_union_left
    have iW : i⊆W := (Finset.subset_union_right : i⊆U∪i).trans Finset.subset_union_left
    have jW : j⊆W := Finset.subset_union_right
    have live (e : Finset α) (he : e∈G) (sub : e⊆W) : e∈G.filter (fun e => e⊆T) :=
      Finset.mem_filter.mpr ⟨he,sub.trans WT⟩
    have gl := live g hg (gU.trans UW)
    have pl := live p ph (pU.trans UW)
    have ql := live q qh (qU.trans UW)
    rcases tested T TA t10 with ⟨c,center⟩|⟨S,small,limited⟩
    · have cg := center g gl
      rw [gab] at cg
      rcases Finset.mem_insert.mp cg with ca|cb
      · exact (pa (ca ▸ center p pl)).elim
      · exact (qb ((Finset.mem_singleton.mp cb) ▸ center q ql)).elim
    · have US : U⊆S := Finset.union_subset (Finset.union_subset (limited g gl) (limited p pl)) (limited q ql)
      exact (Finset.card_le_card (Finset.union_subset (Finset.union_subset US (limited i (live i hi iW)))
        (limited j (live j hj jW)))).trans small
  have cu (i : Finset α) (hi : i∈G) : (U∪i).card≤4 := by
    simpa only [Finset.union_assoc,Finset.union_self] using cap i hi i hi
  by_cases done : ∀e∈G,e⊆U
  · refine ⟨U,?_,done⟩
    exact (Finset.card_le_card (Finset.subset_union_left : U⊆U∪g)).trans (cu g hg)
  · have ex : ∃i∈G, ¬i⊆U := by
      by_contra bad
      apply done
      intro j hj
      by_contra ns
      exact bad ⟨j,hj,ns⟩
    obtain ⟨i,hi,extra⟩ := ex
    have bigger : U.card<(U∪i).card := by
      by_contra! small
      have eq : U=U∪i := Finset.eq_of_subset_of_card_le Finset.subset_union_left small
      exact extra (eq.symm ▸ (Finset.subset_union_right : i⊆U∪i))
    have ci := cu i hi
    have four : (U∪i).card=4 := by omega
    refine ⟨U∪i,ci,?_⟩
    intro j hj
    have cj := cap i hi j hj
    have eq : U∪i=(U∪i)∪j := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact eq.symm ▸ (Finset.subset_union_right : j⊆(U∪i)∪j)

end Erdos132.TenLocalMarkedSupport
#print axioms Erdos132.TenLocalMarkedSupport.lift_ten
