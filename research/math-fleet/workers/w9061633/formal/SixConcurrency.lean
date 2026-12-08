import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

/-! Incidence lemmas for the six intersecting large lines of Erdős 19.
The lines in a pencil all contain its center. A line missing the center
crosses the pencil at as many distinct points as there are pencil lines. -/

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

/-- A point lying on at least two and at most five of six mutually intersecting
linear lines forces nine repeated incidences. -/
theorem nonconcurrent_excess (S : Finset (Finset V)) (v : V)
    (six : S.card=6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a ∩ b).card≤1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a ∩ b).Nonempty)
    (two : 2≤(S.filter (fun e => v∈e)).card)
    (five : (S.filter (fun e => v∈e)).card≤5) :
    (S.biUnion id).card+9 ≤ ∑ e ∈ S, e.card := by
  classical
  let P := S.filter (fun e => v∈e)
  let Q := S \ P
  have sub : P⊆S := Finset.filter_subset _ _
  have all : P∪Q=S := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset sub]
  have dis : Disjoint P Q := Finset.disjoint_sdiff
  have incl : ∀ e∈P, v∈e := fun e h => (Finset.mem_filter.mp h).2
  have keep := E19Pencil.pencil_union P v incl
  have nP : 2≤P.card := two
  have mP : P.card≤5 := five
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
  have arith : 10≤P.card+P.card*(6-P.card) := by
    have options : P.card=2 ∨ P.card=3 ∨ P.card=4 ∨ P.card=5 := by omega
    rcases options with h|h|h|h <;> rw [h] <;> decide
  omega

/-- A six-clique on thirteen points with at most 21 total incidences has a hub. -/
theorem six_concurrent (S : Finset (Finset V)) (six : S.card=6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a∩b).card≤1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a≠b → (a∩b).Nonempty)
    (support : (S.biUnion id).card=13) (incidence : (∑ e ∈ S,e.card)≤21) :
    ∃ v : V, ∀ b∈S, v∈b := by
  classical
  obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  obtain ⟨v,hv⟩ := clique a ha b hb diff
  let P := S.filter (fun e => v∈e)
  have pair : ({a,b}:Finset (Finset V))⊆P := by
    intro c hc
    rcases Finset.mem_insert.mp hc with x|x
    · subst c; exact Finset.mem_filter.mpr ⟨ha,(Finset.mem_inter.mp hv).1⟩
    · have eq := Finset.mem_singleton.mp x
      subst c; exact Finset.mem_filter.mpr ⟨hb,(Finset.mem_inter.mp hv).2⟩
  have two := Finset.card_le_card pair
  rw [Finset.card_pair diff] at two
  by_cases five : P.card≤5
  · have bad := nonconcurrent_excess S v six linear clique two five
    omega
  · have eq : P=S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    exact ⟨v,fun b hb => (Finset.mem_filter.mp (eq.symm ▸ hb : b∈P)).2⟩

end E19FullSupport
