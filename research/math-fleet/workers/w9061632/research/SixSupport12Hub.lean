module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open scoped BigOperators
/-! The pencil and outside-union estimates are adapted from W9061633, commit 4fe9ef273da66c5c8d8eb071511e86f518af34db, by W9061632. -/
namespace E19Pencil
open Finset

variable {V : Type*} [DecidableEq V]

theorem pencil_crossing (P : Finset (Finset V)) (b : Finset V) (v : V)
    (hv : ∀ e ∈ P, v ∈ e) (hbv : v ∉ b)
    (hlin : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1)
    (hmeet : ∀ e ∈ P, (b ∩ e).Nonempty) :
    P.card ≤ (b ∩ P.biUnion id).card := by
  classical
  let pick (e : Finset V) (he : e ∈ P) := Classical.choose (hmeet e he)
  have hp (e : Finset V) (he : e ∈ P) : pick e he ∈ b ∩ e :=
    Classical.choose_spec (hmeet e he)
  let fn : Finset V → V := fun e => if h : e ∈ P then pick e h else v
  apply Finset.card_le_card_of_injOn fn
  · intro e he
    have mem := Finset.mem_inter.mp (hp e he)
    simp only [fn, dif_pos he]
    exact Finset.mem_inter.mpr ⟨mem.1, Finset.mem_biUnion.mpr ⟨e, he, mem.2⟩⟩
  · intro e he f hf eq
    by_contra hne
    have ee : pick e he = pick f hf := by simpa only [fn, dif_pos he, dif_pos hf] using eq
    have xne : pick e he ≠ v := fun h => hbv (h ▸ (Finset.mem_inter.mp (hp e he)).1)
    have happy : ({pick e he, v} : Finset V) ⊆ e ∩ f := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hx | hz
      · subst w
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (hp e he)).2, by rw [ee]; exact (Finset.mem_inter.mp (hp f hf)).2⟩
      · have hz' := Finset.mem_singleton.mp hz
        subst w
        exact Finset.mem_inter.mpr ⟨hv e he, hv f hf⟩
    have lower := Finset.card_le_card happy
    rw [Finset.card_pair xne] at lower
    have upper := hlin e he f hf hne
    omega

theorem pencil_union (P : Finset (Finset V)) (v : V)
    (hv : ∀ e ∈ P, v ∈ e) :
    (P.biUnion id).card + P.card ≤ (∑ e ∈ P, e.card) + 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert e P he ih =>
    have hold : ∀ f ∈ P, v ∈ f := fun f hf => hv f (Finset.mem_insert_of_mem hf)
    have hone : v ∈ e := hv e (Finset.mem_insert_self ..)
    by_cases hP : P.Nonempty
    · obtain ⟨f, hf⟩ := hP
      have hu : v ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨f, hf, hold f hf⟩
      have hi : 1 ≤ (e ∩ P.biUnion id).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hone, hu⟩⟩
      have hu' := Finset.card_union_add_card_inter e (P.biUnion id)
      have prev := ih hold
      simp only [Finset.biUnion_insert, id_eq, Finset.card_insert_of_notMem he,
        Finset.sum_insert he]
      omega
    · have emp := Finset.not_nonempty_iff_eq_empty.mp hP
      subst P
      simp
end E19Pencil

/-! W9061633. An incidence bound for nonconcurrent cliques of six linear blocks.
The pencil crossing and pencil union lemmas are due to the W9061632 argument. -/
namespace E19FullSupport
open Finset
variable {V : Type*} [DecidableEq V]

theorem outside_union (U : Finset V) (Q : Finset (Finset V)) (m : ℕ)
    (hits : ∀ b ∈ Q, m ≤ (U ∩ b).card) :
    (U ∪ Q.biUnion id).card + m * Q.card ≤ U.card + ∑ b ∈ Q, b.card := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert b Q hb ih =>
    have old := ih (fun c hc => hits c (Finset.mem_insert_of_mem hc))
    have small := hits b (Finset.mem_insert_self ..)
    have grow : U ∩ b ⊆ (U ∪ Q.biUnion id) ∩ b := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    have lower := small.trans (Finset.card_le_card grow)
    have card := Finset.card_union_add_card_inter (U ∪ Q.biUnion id) b
    have eq : U ∪ (insert b Q).biUnion id = (U ∪ Q.biUnion id) ∪ b := by
      simp only [Finset.biUnion_insert, id_eq, Finset.union_assoc, Finset.union_left_comm,
        Finset.union_comm]
    rw [eq, Finset.card_insert_of_notMem hb, Nat.mul_add, Nat.mul_one, Finset.sum_insert hb]
    omega

theorem pencil_excess (S : Finset (Finset V)) (v : V)
    (six : S.card=6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a ∩ b).card≤1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a ∩ b).Nonempty)
    : (S.biUnion id).card + (S.filter (fun e => v∈e)).card +
      (S.filter (fun e => v∈e)).card * (6-(S.filter (fun e => v∈e)).card) ≤
      (∑ e ∈ S, e.card) + 1 := by
  classical
  let P := S.filter (fun e => v∈e)
  let Q := S \ P
  have sub : P⊆S := Finset.filter_subset _ _
  have all : P∪Q=S := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset sub]
  have dis : Disjoint P Q := Finset.disjoint_sdiff
  have incl : ∀ e∈P, v∈e := fun e h => (Finset.mem_filter.mp h).2
  have keep := E19Pencil.pencil_union P v incl
  have cardQ : Q.card=6-P.card := by simpa [Q,six] using Finset.card_sdiff_of_subset sub
  have crossed (b : Finset V) (hb : b∈Q) : P.card≤((P.biUnion id)∩b).card := by
    have hh := Finset.mem_sdiff.mp hb
    have outside : v∉b := fun inB => hh.2 (Finset.mem_filter.mpr ⟨hh.1,inB⟩)
    rw [Finset.inter_comm]
    apply E19Pencil.pencil_crossing P b v incl outside
      (fun e he f hf ne => linear e (sub he) f (sub hf) ne)
    intro e he
    exact clique b hh.1 e (sub he) (fun eq => hh.2 (eq ▸ he))
  have outer := outside_union (P.biUnion id) Q P.card crossed
  have joined : P.biUnion id ∪ Q.biUnion id = S.biUnion id := by
    rw [←Finset.union_biUnion,all]
  rw [joined,cardQ] at outer
  have sum : (∑ e∈P,e.card)+(∑ e∈Q,e.card)=∑ e∈S,e.card := by
    rw [←Finset.sum_union dis,all]
  change (S.biUnion id).card + P.card + P.card * (6-P.card) ≤ _
  omega

end E19FullSupport

namespace E19FullSupport
open Finset

theorem erased_pairwise (S : Finset (Finset (Fin 13))) (v : Fin 13)
    (linear : ∀ a∈S, ∀ b∈S, a≠b → (a∩b).card≤1)
    (hub : ∀ a∈S, v∈a) : (S : Set _).PairwiseDisjoint (fun b => b.erase v) := by
  classical
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro t ta tb
  obtain ⟨tv,ta'⟩ := Finset.mem_erase.mp ta
  have tb' := (Finset.mem_erase.mp tb).2
  exact tv (Finset.card_le_one.mp (linear a ha b hb ne) t (Finset.mem_inter.mpr ⟨ta',tb'⟩)
    v (Finset.mem_inter.mpr ⟨hub a ha,hub b hb⟩))


end E19FullSupport


namespace E19Twelve
open Finset

/-- Fifteen two-line pencils cannot occupy only twelve sites unless a site
belongs to at least three lines. -/
theorem triple_point (S : Finset (Finset (Fin 13))) (six : S.card = 6)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty)
    (support : (S.biUnion id).card = 12) :
    ∃ v : Fin 13, 3 ≤ (S.filter (fun e => v ∈ e)).card := by
  classical
  by_contra no
  have cap (v : Fin 13) : (S.filter (fun e => v ∈ e)).card ≤ 2 := by
    by_contra h
    exact no ⟨v,by omega⟩
  let pairs := S.powersetCard 2
  have pin (q : Finset (Finset (Fin 13))) (hq : q ∈ pairs) :
      ∃ v ∈ S.biUnion id, q = S.filter (fun e => v ∈ e) := by
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp size
    have ha : a ∈ S := sub (by simp)
    have hb : b ∈ S := sub (by simp)
    obtain ⟨v,meet⟩ := clique a ha b hb ne
    obtain ⟨va,vb⟩ := Finset.mem_inter.mp meet
    refine ⟨v,Finset.mem_biUnion.mpr ⟨a,ha,va⟩,Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨ha,va⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hb,vb⟩)⟩
    · simpa only [Finset.card_pair ne] using cap v
  let locate (q : Finset (Finset (Fin 13))) :=
    if h : q ∈ pairs then Classical.choose (pin q h) else 0
  have loc (q) (hq : q ∈ pairs) :
      locate q ∈ S.biUnion id ∧ q = S.filter (fun e => locate q ∈ e) := by
    simpa only [locate, dif_pos hq] using Classical.choose_spec (pin q hq)
  have bound : pairs.card ≤ (S.biUnion id).card :=
    Finset.card_le_card_of_injOn locate (fun q h => (loc q h).1)
      (fun a ha b hb h => (loc a ha).2.trans
        ((congrArg (fun t => S.filter (fun e => t ∈ e)) h).trans (loc b hb).2.symm))
  have count : pairs.card = 15 := by
    change (S.powersetCard 2).card = 15
    rw [Finset.card_powersetCard,six]
    decide
  omega

private theorem outside_hub (S : Finset (Finset (Fin 13))) (v : Fin 13) (six : S.card = 6)
    (support : (S.biUnion id).card = 12)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (sizes : ∀ a ∈ S, 3 ≤ a.card) (hub : ∀ a ∈ S, v ∈ a) : False := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have present : v ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨a,ha,hub a ha⟩
  have sub : S.biUnion (fun b => b.erase v) ⊆ (S.biUnion id).erase v := by
    intro x hx
    obtain ⟨b,hb,mem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp mem
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_biUnion.mpr ⟨b,hb,inside⟩⟩
  have max := Finset.card_le_card sub
  rw [Finset.card_biUnion (E19FullSupport.erased_pairwise S v linear hub),
    Finset.card_erase_of_mem present, support] at max
  have lo : (∑ _b ∈ S, (2 : Nat)) ≤ ∑ b ∈ S, (b.erase v).card := by
    apply Finset.sum_le_sum
    intro b hb
    rw [Finset.card_erase_of_mem (hub b hb)]
    have := sizes b hb
    omega
  simp only [Finset.sum_const,six,smul_eq_mul] at lo
  omega

/-- Every six-line obstruction on twelve occupied points with at most
twenty-one incidences has a fivefold pencil. It uses all twenty-one incidences. -/
theorem fivefold_hub (S : Finset (Finset (Fin 13))) (six : S.card = 6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty)
    (sizes : ∀ a ∈ S, 3 ≤ a.card) (support : (S.biUnion id).card = 12)
    (incidence : (∑ b ∈ S, b.card) ≤ 21) :
    ∃ v : Fin 13, (S.filter (fun e => v ∈ e)).card = 5 ∧ (∑ b ∈ S, b.card) = 21 := by
  classical
  obtain ⟨v,three⟩ := triple_point S six clique support
  let P := S.filter (fun e => v ∈ e)
  have sub : P ⊆ S := Finset.filter_subset _ _
  have atMost := Finset.card_le_card sub
  have upper : P.card ≤ 5 := by
    by_contra notFive
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have all (b) (hb : b ∈ S) : v ∈ b := (Finset.mem_filter.mp (eq.symm ▸ hb : b ∈ P)).2
    exact outside_hub S v six support linear sizes all
  change 3 ≤ P.card at three
  have lower := E19FullSupport.pencil_excess S v six linear clique
  change (S.biUnion id).card + P.card + P.card * (6 - P.card) ≤ _ at lower
  have cases : P.card = 3 ∨ P.card = 4 ∨ P.card = 5 := by omega
  rcases cases with h|h|h <;> rw [h,support] at lower
  · omega
  · omega
  · exact ⟨v,h,by omega⟩

#print axioms triple_point
#print axioms fivefold_hub
end E19Twelve

namespace E19Twelve
open Finset

/-- Five integer block sizes of at least three and sum sixteen have one four
and four threes. The statement also identifies the four-element line. -/
theorem unique_quad {V : Type} [DecidableEq V] (P : Finset (Finset V))
    (five : P.card = 5) (total : (∑ e ∈ P, e.card) = 16)
    (atleast : ∀ b ∈ P, 3 ≤ b.card) :
    ∃ q ∈ P, q.card = 4 ∧ ∀ b ∈ P.erase q, b.card = 3 := by
  classical
  have big : ∃ q ∈ P, 4 ≤ q.card := by
    by_contra no
    have cap (e) (he : e ∈ P) : e.card ≤ 3 := by
      by_contra h
      exact no ⟨e,he,by omega⟩
    have count : (∑ e ∈ P, e.card) ≤ ∑ _e ∈ P, (3 : Nat) := Finset.sum_le_sum cap
    simp only [Finset.sum_const, five, smul_eq_mul] at count
    omega
  obtain ⟨q,hq,large⟩ := big
  have rest : (P.erase q).card = 4 := by rw [Finset.card_erase_of_mem hq,five]
  have lows : (∑ _e ∈ P.erase q, (3 : Nat)) ≤ ∑ e ∈ P.erase q, e.card :=
    Finset.sum_le_sum fun e he => atleast e (Finset.mem_of_mem_erase he)
  simp only [Finset.sum_const,rest,smul_eq_mul] at lows
  have split := Finset.add_sum_erase P Finset.card hq
  have qsize : q.card = 4 := by omega
  refine ⟨q,hq,qsize,?_⟩
  intro b hb
  have rest' : ((P.erase q).erase b).card = 3 := by rw [Finset.card_erase_of_mem hb,rest]
  have lows' : (∑ _e ∈ (P.erase q).erase b, (3 : Nat)) ≤ ∑ e ∈ (P.erase q).erase b, e.card :=
    Finset.sum_le_sum fun e he => atleast e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
  simp only [Finset.sum_const,rest',smul_eq_mul] at lows'
  have split' := Finset.add_sum_erase (P.erase q) Finset.card hb
  have bmin := atleast b (Finset.mem_of_mem_erase hb)
  omega

/-- The sixth line is the five-point transversal of the pencil. Four pencil
lines are triples and the fifth is a quadrilateral. -/
theorem six_line_sizes (S : Finset (Finset (Fin 13))) (six : S.card = 6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty)
    (sizes : ∀ a ∈ S, 3 ≤ a.card ∧ a.card ≤ 5) (support : (S.biUnion id).card = 12)
    (incidence : (∑ b ∈ S, b.card) ≤ 21) :
    ∃ v : Fin 13, ∃ b ∈ S, ∃ q ∈ S.erase b,
      (S.erase b).card = 5 ∧ v ∉ b ∧ (∀ e ∈ S.erase b, v ∈ e) ∧
      b.card = 5 ∧ b ⊆ (S.erase b).biUnion id ∧ q.card = 4 ∧
      ∀ e ∈ (S.erase b).erase q, e.card = 3 := by
  classical
  obtain ⟨v,cv,sumAll⟩ := fivefold_hub S six linear clique (fun a ha => (sizes a ha).1) support incidence
  let P := S.filter fun e => v ∈ e
  change P.card = 5 at cv
  have sub : P ⊆ S := Finset.filter_subset _ _
  have count : (S \ P).card = 1 := by rw [Finset.card_sdiff_of_subset sub,six,cv]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (S \ P).card by omega)
  obtain ⟨inS,outside⟩ := Finset.mem_sdiff.mp hb
  have noHub : v ∉ b := fun h => outside (Finset.mem_filter.mpr ⟨inS,h⟩)
  have cardErase : (S.erase b).card = 5 := by rw [Finset.card_erase_of_mem inS,six]
  have sub' : P ⊆ S.erase b := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun eq => outside (eq ▸ he),sub he⟩
  have equal : P = S.erase b := Finset.eq_of_subset_of_card_le sub' (by omega)
  have hub (e) (he : e ∈ S.erase b) : v ∈ e :=
    (Finset.mem_filter.mp (equal.symm ▸ he : e ∈ P)).2
  have cross := E19Pencil.pencil_crossing (S.erase b) b v hub noHub
    (fun e he f hf => linear e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf))
    (fun e he => clique b inS e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he).symm)
  have cap : (b ∩ (S.erase b).biUnion id).card ≤ b.card :=
    Finset.card_le_card (Finset.inter_subset_left)
  have upper := (sizes b inS).2
  have bsize : b.card = 5 := by omega
  have beq : b ∩ (S.erase b).biUnion id = b :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have bin : b ⊆ (S.erase b).biUnion id := fun x hx =>
    (Finset.mem_inter.mp (beq.symm ▸ hx : x ∈ b ∩ (S.erase b).biUnion id)).2
  have split := Finset.add_sum_erase S Finset.card inS
  have restSum : (∑ e ∈ S.erase b, e.card) = 16 := by omega
  obtain ⟨q,hq,qsize,triples⟩ := unique_quad (S.erase b) cardErase restSum
    (fun e he => (sizes e (Finset.mem_of_mem_erase he)).1)
  exact ⟨v,b,inS,q,hq,cardErase,noHub,hub,bsize,bin,qsize,triples⟩

#print axioms unique_quad
#print axioms six_line_sizes
end E19Twelve
