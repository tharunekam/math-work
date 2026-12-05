import GraphOddCuts
import GraphFactorCut
import GraphFactorLocal

/-! Transfer the half-edge deficiency calculation to the original graph's degree sums. -/
namespace Ramsey552.GraphOriginalCuts
open SimpleGraph Finset Ramsey552.FiniteRestore Ramsey552.GraphIncidence
open Ramsey552.GadgetCardinality Ramsey552.NormalizeCuts Ramsey552.RestoreCases Ramsey552.FactorCuts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def crossingEquiv (S T : Finset V) :
    {p : Port G // p.val.1 ∈ T ∧ p.val.2 ∈ S} ≃
      (v : T) × ↑(G.neighborFinset v.val ∩ S) where
  toFun p := ⟨⟨p.val.val.1,p.property.1⟩,⟨p.val.val.2,
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr p.val.property,p.property.2⟩⟩⟩
  invFun p := ⟨⟨(p.1.val,p.2.val),(G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp p.2.property).1⟩,p.1.property,(Finset.mem_inter.mp p.2.property).2⟩
  left_inv := by rintro ⟨⟨⟨x,y⟩,hxy⟩,xt,ys⟩; rfl
  right_inv := by rintro ⟨⟨v,ht⟩,⟨w,hw⟩⟩; rfl

/-- Count the T-to-S ports by the intersections of actual neighborhoods with S. -/
theorem crossing_count (ps : Enumeration (Port G)) (S T : Finset V) :
    num ps.elems (fun p => p.val.1 ∈ T ∧ p.val.2 ∈ S) =
      ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  classical
  rw [GraphIncidence.count_subtype, Nat.card_congr (crossingEquiv G S T),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.univ_eq_attach, Finset.sum_attach T (fun v => (G.neighborFinset v ∩ S).card)]

private theorem total_ports (ps : Enumeration (Port G)) (T : Finset V) :
    num ps.elems (fun p => p.val.1 ∈ T) = ∑ v ∈ T, G.degree v := by
  classical
  calc
    _ = num ps.elems (fun p => p.val.1 ∈ T ∧ p.val.2 ∈ (Finset.univ : Finset V)) :=
      numCongr _ _ _ (fun p => by simp)
    _ = _ := by simpa using crossing_count G ps (Finset.univ : Finset V) T

private theorem weighted_finset (vs : Enumeration V) (p : V → Prop) (f : V → Nat)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ p v) :
    weighted vs.elems p f = ∑ v ∈ S, f v := by
  classical
  change Ramsey552.CountInvariance.sumOn vs.elems (fun v => if p v then f v else 0) = _
  rw [GraphOddCuts.enum_sum, ← Finset.sum_filter]
  have eq : (Finset.univ.filter p) = S := by ext v; simpa using (hS v).symm
  rw [eq]

/-- Two distinct components cannot survive an empty deletion. -/
theorem few_components (free : ¬ (cycleGraph 4).IsContained G) (d : Nat)
    (lower : ∀ v, d ≤ G.degree v) (scale : 15*Fintype.card V+240*d<16*(d*d)) :
    Nat.card G.ConnectedComponent ≤ 1 := by
  classical
  have iso := Nat.card_congr (SimpleGraph.induceUnivIso G).connectedComponentEquiv
  by_contra! h
  have two : 2 ≤ Nat.card (G.induce (↑((∅ : Finset V)ᶜ) : Set V)).ConnectedComponent := by
    have full : 2 ≤ Nat.card (G.induce (Set.univ : Set V)).ConnectedComponent := by omega
    simpa only [Finset.compl_empty, Finset.coe_univ] using full
  have bad := GraphToughness.component_bound G free d lower ∅ scale two
  simp only [Finset.card_empty] at bad
  omega

/-- The handshake identity and an even k force even total deletion demand. -/
theorem even_demands (k : Nat) (hk : k%2=0) (lower : ∀ v, k ≤ G.degree v) :
    (∑ v, (G.degree v-k)) % 2 = 0 := by
  classical
  have add : (∑ v, (G.degree v-k)) + ∑ _v : V, k = ∑ v, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (lower v))
  have even : (∑ _v : V, k)%2=0 := by simp [Nat.mul_mod,hk]
  rw [G.sum_degrees_eq_twice_card_edges] at add
  omega

/-- For arbitrary starting token deletions, all the standard f-factor cuts hold. -/
theorem cuts (spare f : V → Nat) (vs : Enumeration V) (ps : Enumeration (Port G))
    (qs : Enumeration (Dummy spare)) (live : Tok (Port G) (Dummy spare) → Prop)
    (free : ¬ (cycleGraph 4).IsContained G) (d c b : Nat) (lower : ∀ v, d ≤ G.degree v)
    (near : Fintype.card V ≤ (d+c)^2) (scale : 45*c+240 < d)
    (mix : (4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (margin : b+1 ≤ d) (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b) (even : (∑ v,f v)%2=0) :
    let g := incidence G spare
    qOdd g live vs ps qs f +
      num ps.elems (fun p => kind g live (g.atPort p)=.t ∧ kind g live (g.atPort (g.opposite p))=.s) +
      weighted vs.elems (fun v => kind g live v=.t) f ≤
      weighted vs.elems (fun v => kind g live v=.s) f + num ps.elems (fun p => kind g live (g.atPort p)=.t) := by
  classical
  let g := incidence G spare
  let S := Finset.univ.filter (fun v => kind g live v=.s)
  let T := Finset.univ.filter (fun v => kind g live v=.t)
  have hS (v : V) : v∈S ↔ kind g live v=.s := by simp [S]
  have hT (v : V) : v∈T ↔ kind g live v=.t := by simp [T]
  have st : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have eq := ((hS v).mp a).symm.trans ((hT v).mp b)
    cases eq
  let q := qOdd g live vs ps qs f
  have odd := GraphOddCuts.q_bound G spare live vs ps qs f S T hS hT
  let x := ∑ v ∈ T,(G.neighborFinset v ∩ S).card
  let r := ∑ v ∈ T,(G.neighborFinset v \ S).card
  have edges : num ps.elems (fun p => kind g live (g.atPort p)=.t ∧ kind g live (g.atPort (g.opposite p))=.s) = x :=
    (numCongr ps.elems _ _ (fun (p : Port G) => and_congr (hT p.val.1).symm (hS p.val.2).symm)).trans (crossing_count G ps S T)
  have degree : num ps.elems (fun p => kind g live (g.atPort p)=.t) = ∑ v ∈ T, G.degree v :=
    (numCongr ps.elems _ _ (fun (p : Port G) => (hT p.val.1).symm)).trans (total_ports G ps T)
  have split : r+x = ∑ v ∈ T, G.degree v := by
    dsimp [r,x]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => (Finset.card_sdiff_add_card_inter _ _).trans (G.card_neighborFinset_eq_degree v))
  have small (es : S=∅) (et : T=∅) : q=0 := by
    have all (v : V) : kind g live v=.u := by
      have ns : kind g live v ≠ .s := fun h => by have := (hS v).mpr h; simp [es] at this
      have nt : kind g live v ≠ .t := fun h => by have := (hT v).mpr h; simp [et] at this
      cases h : kind g live v <;> simp_all
    exact GraphOddCuts.q_empty G spare live vs ps qs f all (few_components G free d lower
      (Erdos552.ExpansionThreshold.threshold scale near)) even
  have ineq : (q:Int) ≤ (∑ v∈S,(f v:Int)) + (∑ v∈T,(((G.neighborFinset v) \ S).card:Int)) - ∑ v∈T,(f v:Int) := by
    by_cases big : 2 ≤ S.card+T.card
    · exact GraphFactorCut.large_cut G free S T st d c b lower near scale mix big f fl fu q odd
    · exact GraphFactorLocal.small_cut G free S T st d b lower (Erdos552.ExpansionThreshold.threshold scale near)
        margin (by omega) f fl fu q small odd
  change q + _ + _ ≤ _ + _
  rw [edges,degree,weighted_finset vs _ f S hS,weighted_finset vs _ f T hT,← split]
  have cast : (q:Int) ≤ ↑(∑ v∈S,f v)+(r:Int)-↑(∑ v∈T,f v) := by simpa [r] using ineq
  omega

end Ramsey552.GraphOriginalCuts

#print axioms Ramsey552.GraphOriginalCuts.cuts
