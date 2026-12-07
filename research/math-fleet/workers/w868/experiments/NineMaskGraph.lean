import W868Draft.NineCoreAttachments
import W868Draft.NineMaskSemantics
import W868Draft.NineCatalogue
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

namespace W868.NineMasks

open SimpleGraph W868.SevenFamily W868.NineCover

/-- Every bit counted by the numerical certificate is a distinct graph
edge, even if the graph is presented through an arbitrary permutation. -/
theorem edge_count_le (E : Nat) (K : SimpleGraph Vertex) (p : Vertex ≃ Vertex)
    (rel : ∀ i j, K.Adj (p i) (p j) ↔ bits E i j = true) :
    edgeCount E ≤ Nat.card K.edgeSet := by
  classical
  have endpoints : ∀ k : Fin 36, ∃ q : Vertex × Vertex,
      q.1 ≠ q.2 ∧ pairIndex q.1.val q.2.val = k.val := by decide
  choose q hq using endpoints
  let A := {k : Fin 36 // E.testBit k.val = true}
  let send (k : A) : K.edgeSet := ⟨s(p (q k.val).1,p (q k.val).2), by
    apply K.mem_edgeSet.mpr
    apply (rel _ _).mpr
    simp [bits,(hq k.val).1,(hq k.val).2,k.property]⟩
  have injective : Function.Injective send := by
    intro k l equal
    have unordered := congrArg (fun e : K.edgeSet => e.val) equal
    change s(p (q k.val).1,p (q k.val).2) = s(p (q l.val).1,p (q l.val).2) at unordered
    apply Subtype.ext
    apply Fin.ext
    rcases Sym2.eq_iff.mp unordered with ⟨a,b⟩ | ⟨a,b⟩
    · have qa := p.injective a
      have qb := p.injective b
      calc
        k.val.val = pairIndex (q k.val).1.val (q k.val).2.val := (hq k.val).2.symm
        _ = pairIndex (q l.val).1.val (q l.val).2.val := by rw [qa,qb]
        _ = l.val.val := (hq l.val).2
    · have qa := p.injective a
      have qb := p.injective b
      calc
        k.val.val = pairIndex (q k.val).1.val (q k.val).2.val := (hq k.val).2.symm
        _ = pairIndex (q l.val).2.val (q l.val).1.val := by rw [qa,qb]
        _ = pairIndex (q l.val).1.val (q l.val).2.val := by
          simp only [pairIndex,Nat.max_comm,Nat.min_comm]
        _ = l.val.val := (hq l.val).2
  have count : Fintype.card A = edgeCount E := by
    rw [Fintype.card_subtype]
    have distinct : ((List.finRange 36).filter (fun k => E.testBit k.val)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange _)
    simpa only [edgeCount,List.toFinset_filter,List.toFinset_finRange] using
      List.toFinset_card_of_nodup distinct
  have bound := Fintype.card_le_of_injective send injective
  rw [count,←Nat.card_eq_fintype_card] at bound
  exact bound

/-- Encode a finite neighbourhood after pulling it back along a graph
permutation. The number of set bits is exactly its original cardinality. -/
theorem neighborhood_mask (p : Vertex ≃ Vertex) (N : Finset Vertex) :
    ∃ s : Mask, cost s = N.card ∧ ∀ i, i ∈ support s ↔ p i ∈ N := by
  classical
  obtain ⟨s,code⟩ := pack_bits (fun i : Vertex => decide (p i ∈ N))
  change Fin 512 at s
  have inside (i : Vertex) : i ∈ support s ↔ p i ∈ N := by
    rw [support_member,code]
    simp only [decide_eq_true_eq]
  have image : (support s).toFinset.map p.toEmbedding = N := by
    ext x
    simp only [Finset.mem_map,List.mem_toFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (inside i).mp hi
    · intro hx
      refine ⟨p.symm x,(inside _).mpr ?_,p.apply_symm_apply x⟩
      simpa only [Equiv.apply_symm_apply] using hx
  have nodup : (support s).Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  refine ⟨s,?_,inside⟩
  calc
    cost s = (support s).toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ = ((support s).toFinset.map p.toEmbedding).card := (Finset.card_map _).symm
    _ = N.card := congrArg Finset.card image

/-- A single checked numerical core supplies the exact positive-neighbourhood
conclusion used by the graph reduction. -/
theorem graph_of_result {E : Nat} (K : SimpleGraph Vertex) (p : Vertex ≃ Vertex)
    (rel : ∀ i j, K.Adj (p i) (p j) ↔ bits E i j = true)
    (verified : Result E (28-edgeCount E)) (L : List (Finset Vertex))
    (allowed : ∀ N ∈ L, Admissible K N)
    (budget : Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28) :
    ∃ f : Vertex → Fin 4, (∀ i j, K.Adj i j → f i ≠ f j) ∧
      ∀ N ∈ L, ∃ c : Fin 4, ∀ i ∈ N, f i ≠ c := by
  classical
  choose encode counted membership using neighborhood_mask p
  let xs := L.map encode
  have legal : ∀ s ∈ xs, Legal E s := by
    intro s hs
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hs
    intro a ha b hb c hc ab ac bc
    exact allowed N hN (p a) ((membership N a).mp ha) (p b) ((membership N b).mp hb)
      (p c) ((membership N c).mp hc) ((rel a b).mpr ab) ((rel a c).mpr ac) ((rel b c).mpr bc)
  have sumCost : (xs.map cost).sum = (L.map Finset.card).sum := by
    simp only [xs,List.map_map,Function.comp_def,counted]
  have fits : (xs.map cost).sum ≤ 28-edgeCount E := by
    rw [sumCost]
    have smaller := edge_count_le E K p rel
    omega
  obtain ⟨c,proper,clear⟩ := verified xs legal fits
  refine ⟨fun i => paint c (p.symm i),?_,?_⟩
  · intro i j edge
    apply proper
    apply (rel _ _).mp
    simpa only [Equiv.apply_symm_apply] using edge
  · intro N hN
    have absent : blocks (encode N) c = false := clear _ (List.mem_map.mpr ⟨N,hN,rfl⟩)
    have not_all : ¬ ∀ k : Fin 4, ∃ v ∈ support (encode N), paint c v = k := by
      intro all
      exact Bool.false_ne_true (absent.symm.trans ((blocks_iff _ _).mpr all))
    obtain ⟨k,hk⟩ := Classical.not_forall.mp not_all
    refine ⟨k,?_⟩
    intro i hi eq
    apply hk
    refine ⟨p.symm i,(membership N _).mpr ?_,eq⟩
    simpa only [Equiv.apply_symm_apply] using hi

private theorem no_four (K : SimpleGraph Vertex) [DecidableRel K.Adj] (free : K.CliqueFree 4) :
    ¬ W868.NineCatalogue.HasFour (fun i j => decide (K.Adj i j)) := by
  rintro ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩
  have hab := of_decide_eq_true ab
  have hac := of_decide_eq_true ac
  have had := of_decide_eq_true ad
  have hbc := of_decide_eq_true bc
  have hbd := of_decide_eq_true bd
  have hcd := of_decide_eq_true cd
  let f : Fin 4 → Vertex := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i ≠ j) : K.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g K := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

/-- The only premises in the final finite reduction are kernel-checked
catalogue completeness and one positive numerical certificate per core. -/
theorem positive_nine_of_catalogue {count : Nat} (table : Fin count → Nat)
    (coverage : W868.NineCatalogue.CoversOrThree 9 count table)
    (verified : ∀ k, Result (table k) (28-edgeCount (table k))) : PositiveNine := by
  classical
  intro K L free allowed budget
  let R : Relation 9 := fun i j => decide (K.Adj i j)
  have diag (i : Vertex) : R i i = false := by simp [R]
  have sym (i j : Vertex) : R i j = R j i := by simp only [R,K.adj_comm]
  rcases coverage R diag sym (no_four K free) with ⟨f,proper⟩ | ⟨k,p,onto,rel⟩
  · refine ⟨fun i => (f i).castLE (by decide),?_,fun N _ => ⟨3,?_⟩⟩
    · intro i j edge same
      apply proper i j (by simpa only [R,decide_eq_true_eq] using edge)
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) same)
    · intro i _ same
      have eq := congrArg Fin.val same
      have small := (f i).isLt
      change (f i).val = 3 at eq
      omega
  · let e : Vertex ≃ Vertex := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
    apply graph_of_result K e (E := table k) ?_ (verified k) L allowed budget
    intro i j
    have same : decide (K.Adj (e i) (e j)) = bits (table k) i j := rel i j
    rw [←same]
    simp only [decide_eq_true_eq]

end W868.NineMasks

#print axioms W868.NineMasks.edge_count_le
#print axioms W868.NineMasks.neighborhood_mask
#print axioms W868.NineMasks.graph_of_result
#print axioms W868.NineMasks.positive_nine_of_catalogue
