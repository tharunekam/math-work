import SeparatedCoinDigits
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace IndependentCoins489584.Separated
open Finset

/-- Feasibility of a signed binary representation with a common sign budget. -/
structure Witness (L m d : ℕ) (P N : Finset ℕ) : Prop where
  posFits : Fits L P
  negFits : Fits L N
  posCount : P.card ≤ m
  negCount : N.card ≤ m
  sum_eq : value P = d + value N

/-- No two exponents with consecutive indices occur on this side. -/
def Spaced (S : Finset ℕ) : Prop := ∀ a ∈ S, a+1 ∉ S

private theorem plus_erase {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    2^a + value (S.erase a) = value S :=
  Finset.add_sum_erase S (fun e : ℕ => (2:ℕ)^e) ha

private theorem plus_insert {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    value (insert a S) = 2^a + value S := by simp only [value, sum_insert ha]

private theorem range_value (a : ℕ) : value (range a) + 1 = 2^a := by
  induction a with
  | zero => simp [value]
  | succ a ih =>
    simp only [value, sum_range_succ, pow_succ] at ih ⊢
    omega

private theorem last_pair {S : Finset ℕ} (hs : ¬ Spaced S) :
    ∃ a ∈ S, a+1 ∈ S ∧ a+2 ∉ S := by
  classical
  unfold Spaced at hs
  push Not at hs
  obtain ⟨x,hx,hx1⟩ := hs
  let C := S.filter (fun i => i+1 ∈ S)
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image C id ⟨x,mem_filter.mpr ⟨hx,hx1⟩⟩
  obtain ⟨h0,h1⟩ := mem_filter.mp ha
  refine ⟨a,h0,h1,?_⟩
  intro h2
  have hi := hm (a+1) (mem_filter.mpr ⟨h1,h2⟩)
  change a+1 ≤ a at hi
  omega

private theorem pair_room {L a : ℕ} {S T : Finset ℕ} (fitS : Fits L S)
    (fitT : Fits L T) (dis : Disjoint S T) (vlt : value S < value T + 2^L)
    (ha : a ∈ S) (ha1 : a+1 ∈ S) : a+2 ≤ L := by
  by_contra h
  have hl := fitS (a+1) ha1
  have hL : L=a+1 := by omega
  have hs : T ⊆ range a := by
    intro i hi
    have ll := fitT i hi
    have h0 : i ≠ a := fun eq => Finset.disjoint_left.mp dis ha (eq ▸ hi)
    have h1 : i ≠ a+1 := fun eq => Finset.disjoint_left.mp dis ha1 (eq ▸ hi)
    apply mem_range.mpr
    omega
  have ts : value T ≤ value (range a) := Finset.sum_le_sum_of_subset hs
  have rt := range_value a
  have e0 := plus_erase ha
  have ep : a+1 ∈ S.erase a := mem_erase.mpr ⟨by omega,ha1⟩
  have e1 := plus_erase ep
  rw [hL] at vlt
  omega

private theorem one_run_transfer {L a : ℕ} {S T : Finset ℕ}
    (sfit : Fits L S) (tfit : Fits L T) (dis : Disjoint S T)
    (ha : a ∈ S) (ha1 : a+1 ∈ S) (ha2 : a+2 ∉ S) (room : a+2 ≤ L) :
    ∃ S' T' : Finset ℕ, Fits L S' ∧ Fits L T' ∧ S'.card+1=S.card ∧
      T'.card=T.card+1 ∧ value S'=value S+2^a ∧ value T'=value T+2^a := by
  let E := (S.erase a).erase (a+1)
  have ep : a+1 ∈ S.erase a := mem_erase.mpr ⟨by omega,ha1⟩
  have sub (i : ℕ) (h : i ∈ E) : i ∈ S := mem_of_mem_erase (mem_of_mem_erase h)
  have ne : a+2 ∉ E := fun h => ha2 (sub _ h)
  have an := Finset.disjoint_left.mp dis ha
  refine ⟨insert (a+2) E,insert a T,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact room
    · exact sfit i (sub i h)
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact sfit _ ha
    · exact tfit i h
  · have ec := card_erase_add_one ep
    have ac := card_erase_add_one ha
    rw [card_insert_of_notMem ne]
    dsimp [E]
    omega
  · exact card_insert_of_notMem an
  · have u := plus_erase ha
    have v := plus_erase ep
    rw [plus_insert ne]
    dsimp [E]
    simp only [pow_succ] at v ⊢
    omega
  · rw [plus_insert an, Nat.add_comm]

/-- From any exact finite signed expansion of a positive offset below 2^L,
obtain disjoint ordinary masks within the same budget in which a longer
(or tied) side has no consecutive exponents. -/
theorem exists_separated_longer {L m d : ℕ} {P₀ N₀ : Finset ℕ}
    (hd : 0 < d) (hdL : d < 2^L) (initial : Witness L m d P₀ N₀) :
    ∃ P N : Finset ℕ, Witness L m d P N ∧ Disjoint P N ∧
      ((N.card ≤ P.card ∧ Spaced P) ∨ (P.card ≤ N.card ∧ Spaced N)) := by
  classical
  let pool := (range (L+1)).powerset
  let choices := (pool.product pool).filter (fun w => Witness L m d w.1 w.2)
  have belongs (P N : Finset ℕ) : (P,N) ∈ choices ↔ Witness L m d P N := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro w
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩,w⟩
      · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (w.posFits i hi))
      · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (w.negFits i hi))
  let length (w : Finset ℕ × Finset ℕ) := w.1.card+w.2.card
  let mass (w : Finset ℕ × Finset ℕ) := value w.1+value w.2
  obtain ⟨t,ht,hmin⟩ := exists_min_image choices length ⟨_,(belongs _ _).mpr initial⟩
  let best := choices.filter (fun w => length w=length t)
  obtain ⟨⟨P,N⟩,hPN,hmax⟩ := exists_max_image best mass ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨hch,heq⟩ := mem_filter.mp hPN
  have w := (belongs P N).mp hch
  have minimal {X Y : Finset ℕ} (ok : Witness L m d X Y) :
      P.card+N.card ≤ X.card+Y.card := by
    calc
      length (P,N) = length t := heq
      _ ≤ length (X,Y) := hmin _ ((belongs _ _).mpr ok)
  have no_improve {X Y : Finset ℕ} (ok : Witness L m d X Y)
      (hc : X.card+Y.card ≤ P.card+N.card) (vg : value P+value N < value X+value Y) : False := by
    have eq : length (X,Y)=length t := (le_antisymm hc (minimal ok)).trans heq
    exact (not_lt_of_ge (hmax _ (mem_filter.mpr ⟨(belongs _ _).mpr ok,eq⟩))) vg
  have dis : Disjoint P N := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hn
    have pc := card_erase_add_one ha
    have nc := card_erase_add_one hn
    have pe := plus_erase ha
    have ne := plus_erase hn
    have ok : Witness L m d (P.erase a) (N.erase a) :=
      ⟨fun i hi => w.posFits i (mem_of_mem_erase hi),fun i hi => w.negFits i (mem_of_mem_erase hi),
       (card_erase_le ..).trans w.posCount,(card_erase_le ..).trans w.negCount,by have := w.sum_eq; omega⟩
    have bad := minimal ok
    omega
  have pval : value P < value N + 2^L := by have := w.sum_eq; omega
  have nval : value N < value P + 2^L := by have := w.sum_eq; omega
  refine ⟨P,N,w,dis,?_⟩
  by_cases ps : Spaced P
  · by_cases ns : Spaced N
    · rcases le_total N.card P.card with hh | hh
      · exact Or.inl ⟨hh,ps⟩
      · exact Or.inr ⟨hh,ns⟩
    · left
      refine ⟨?_,ps⟩
      by_contra bad
      obtain ⟨b,h0,h1,h2⟩ := last_pair ns
      obtain ⟨Y,X,fy,fx,cy,cx,vy,vx⟩ := one_run_transfer w.negFits w.posFits dis.symm h0 h1 h2
        (pair_room w.negFits w.posFits dis.symm nval h0 h1)
      have pos := Nat.two_pow_pos b
      exact no_improve (X:=X) (Y:=Y) ⟨fx,fy,by have := w.negCount; omega,
        by have := w.negCount; omega, by have := w.sum_eq; omega⟩ (by omega) (by omega)
  · obtain ⟨a,h0,h1,h2⟩ := last_pair ps
    have pr := pair_room w.posFits w.negFits dis pval h0 h1
    by_cases ns : Spaced N
    · right
      refine ⟨?_,ns⟩
      by_contra bad
      obtain ⟨X,Y,fx,fy,cx,cy,vx,vy⟩ := one_run_transfer w.posFits w.negFits dis h0 h1 h2 pr
      have pos := Nat.two_pow_pos a
      exact no_improve (X:=X) (Y:=Y) ⟨fx,fy,by have := w.posCount; omega,
        by have := w.posCount; omega, by have := w.sum_eq; omega⟩ (by omega) (by omega)
    · obtain ⟨b,g0,g1,g2⟩ := last_pair ns
      obtain ⟨X,Y,fx,fy,cx,cy,v,vv⟩ := opposite_runs_improve w.posFits w.negFits dis
        h0 h1 h2 g0 g1 g2 pr (pair_room w.negFits w.posFits dis.symm nval g0 g1)
      exact (no_improve (X:=X) (Y:=Y) ⟨fx,fy,cx.trans w.posCount,cy.trans w.negCount,
        by have := w.sum_eq; omega⟩ (by omega) vv).elim

end IndependentCoins489584.Separated

#print axioms IndependentCoins489584.Separated.exists_separated_longer
