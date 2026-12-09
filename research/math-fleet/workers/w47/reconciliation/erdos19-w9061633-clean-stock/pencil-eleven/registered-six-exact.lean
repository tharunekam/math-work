import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

namespace E19PairBudget
open Finset
open scoped BigOperators

theorem total_pairs {n : ℕ} (L : Finset (Finset (Fin n)))
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin n, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    ∑ b ∈ L, b.card.choose 2 = n.choose 2 := by
  classical
  have disjoint : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    obtain ⟨sa,two⟩ := Finset.mem_powersetCard.mp pa
    obtain ⟨sb,_⟩ := Finset.mem_powersetCard.mp pb
    have sub : p ⊆ a ∩ b := fun v hv => Finset.mem_inter.mpr ⟨sa hv,sb hv⟩
    have le := Finset.card_le_card sub
    have bound := linear a ha b hb ne
    omega
  have allPairs : L.biUnion (fun b => b.powersetCard 2) = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp inB).2⟩
    · intro hp
      have two := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨b,hb,hi,hj⟩ := cover i j ne
      apply Finset.mem_biUnion.mpr
      exact ⟨b,hb,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩,two⟩⟩
  have count := congrArg Finset.card allPairs
  simpa only [Finset.card_biUnion disjoint,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using count

def cost (b : Finset (Fin 13)) := b.card.choose 2 - 1

theorem savings (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b) + L.card = 78 := by
  classical
  have removeDoubles : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b = ∑ b ∈ L, cost b := by
    apply Finset.sum_filter_of_ne
    intro b hb nonzero
    have lower := minimum b hb
    by_contra! small
    have two : b.card = 2 := by omega
    exact nonzero (by simp [cost,two])
  have term (b : Finset (Fin 13)) (hb : b ∈ L) : cost b + 1 = b.card.choose 2 := by
    have pos := Nat.choose_pos (minimum b hb)
    unfold cost
    omega
  calc
    _ = (∑ b ∈ L, cost b) + ∑ _b ∈ L, 1 := by simp [removeDoubles]
    _ = ∑ b ∈ L, (cost b + 1) := Finset.sum_add_distrib.symm
    _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl term
    _ = 78 := (total_pairs L linear cover).trans (by decide)

theorem budget_23 (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (size : 55 ≤ L.card) : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b ≤ 23 := by
  have exactTotal := savings L minimum linear cover
  omega

theorem six_size_sum (S : Finset (Finset (Fin 13)))
    (small : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (six : S.card = 6) (budget : ∑ b ∈ S, cost b ≤ 23) :
    ∑ b ∈ S, b.card ≤ 21 := by
  have each {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) : 3*r ≤ r.choose 2 - 1 + 7 := by
    interval_cases r <;> decide
  have linearBound : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, cost b) + 42 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ b ∈ S, (cost b + 7) :=
        Finset.sum_le_sum fun b hb => each (small b hb).1 (small b hb).2
      _ = _ := by simp [Finset.sum_add_distrib,six]
  omega

end E19PairBudget


/- Incidence lemmas for the six intersecting large lines of Erdős 19.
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

/- W9061633. An incidence bound for nonconcurrent cliques of six linear blocks.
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


namespace E19FullSupport
open Finset

/-- A nonedge permits the only color identification needed on six vertices. -/
theorem six_clique {V : Type*} [DecidableEq V] (S : Finset (Finset V)) (six : S.card=6)
    (hard : ¬∃ c : S → Fin 5, ∀ a b : S, a≠b → (a.val ∩ b.val).Nonempty → c a≠c b) :
    ∀ a∈S, ∀ b∈S, a≠b → (a∩b).Nonempty := by
  classical
  intro a ha b hb ab
  by_contra disj
  have q : Fintype.card (S.erase a)=5 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem ha,six]
  let colors : (S.erase a) ≃ Fin 5 := Fintype.equivFinOfCardEq q
  let fold (x : S) : S.erase a :=
    if h : x.val=a then ⟨b,Finset.mem_erase.mpr ⟨ab.symm,hb⟩⟩
    else ⟨x.val,Finset.mem_erase.mpr ⟨h,x.property⟩⟩
  apply hard
  refine ⟨fun x => colors (fold x),?_⟩
  intro x y xy meet eq
  have same := congrArg Subtype.val (colors.injective eq)
  by_cases hx : x.val=a
  · by_cases hy : y.val=a
    · exact xy (Subtype.ext (hx.trans hy.symm))
    · have by' : b=y.val := by simpa only [fold,dif_pos hx,dif_neg hy] using same
      exact disj (by simpa only [hx,←by'] using meet)
  · by_cases hy : y.val=a
    · have xb : x.val=b := by simpa only [fold,dif_neg hx,dif_pos hy] using same
      exact disj (by simpa only [xb,hy,Finset.inter_comm b a] using meet)
    · exact xy (Subtype.ext (by simpa only [fold,dif_neg hx,dif_neg hy] using same))

/-- Erasing the hub separates the disjoint petals of a linear pencil. -/
theorem erased_pairwise (S : Finset (Finset (Fin 13))) (v : Fin 13)
    (linear : ∀ a∈S, ∀ b∈S, a≠b → (a∩b).card≤1)
    (hub : ∀ a∈S, v∈a) : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b : Finset (Fin 13) => b.erase v) := by
  classical
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro t ta tb
  obtain ⟨tv,ta'⟩ := Finset.mem_erase.mp ta
  have tb' := (Finset.mem_erase.mp tb).2
  exact tv (Finset.card_le_one.mp (linear a ha b hb ne) t (Finset.mem_inter.mpr ⟨ta',tb'⟩)
    v (Finset.mem_inter.mpr ⟨hub a ha,hub b hb⟩))

/-- Six disjoint petals, each of size at least two, fill the twelve non-hub
points. In particular every line has exactly two tips. -/
theorem two_tips (S : Finset (Finset (Fin 13))) (six : S.card=6) (v : Fin 13)
    (linear : ∀ a∈S, ∀ b∈S, a≠b → (a∩b).card≤1)
    (hub : ∀ a∈S, v∈a) (big : ∀ a∈S, 3≤a.card) :
    ∀ a∈S, (a.erase v).card=2 := by
  classical
  have inside : S.biUnion (fun a => a.erase v) ⊆ Finset.univ.erase v := by
    intro t ht
    obtain ⟨a,_,mem⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mem).1,Finset.mem_univ _⟩
  have cap := Finset.card_le_card inside
  rw [Finset.card_biUnion (erased_pairwise S v linear hub),
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin] at cap
  have lower (a : Finset (Fin 13)) (ha : a∈S) : 2≤(a.erase v).card := by
    rw [Finset.card_erase_of_mem (hub a ha)]
    have := big a ha
    omega
  intro a ha
  have left : ∑ b∈S.erase a,(2 : ℕ) ≤ ∑ b∈S.erase a,(b.erase v).card :=
    Finset.sum_le_sum fun b hb => lower b (Finset.mem_of_mem_erase hb)
  have rest : 10≤∑ b∈S.erase a,(b.erase v).card := by
    simpa only [Finset.sum_const,Finset.card_erase_of_mem ha,six,smul_eq_mul] using left
  have all := Finset.add_sum_erase S (fun b : Finset (Fin 13) => (b.erase v).card) ha
  have pos := lower a ha
  omega

end E19FullSupport


namespace E19FullSupport
open Finset

def canonicalTriple (j : Fin 6) : Finset (Fin 13) :=
  {Fin.last 12, ((@finProdFinEquiv 6 2) (j,(0:Fin 2))).castSucc,
                 ((@finProdFinEquiv 6 2) (j,(1:Fin 2))).castSucc}

/-- Label the six disjoint pairs of tips by consecutive pairs with the hub last. -/
theorem pencil_coordinates (S : Finset (Finset (Fin 13))) (six : S.card=6)
    (v : Fin 13) (hub : ∀ a∈S, v∈a) (two : ∀ a∈S,(a.erase v).card=2)
    (disj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun a : Finset (Fin 13) => a.erase v)) :
    ∃ e : Fin 13 ≃ Fin 13, S.image (fun a => a.map e.toEmbedding) =
      Finset.univ.image canonicalTriple := by
  classical
  let line : Fin 6 ≃ S := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using six : Fintype.card S=6)).symm
  let pick (j : Fin 6) : Fin 2 ≃ ((line j).val.erase v) := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using two _ (line j).property)).symm
  let tip (z : Fin 6 × Fin 2) : Fin 13 := ((pick z.1) z.2).val
  have mem (j : Fin 6) (t : Fin 2) : tip (j,t)∈(line j).val.erase v := ((pick j) t).property
  have diff (z : Fin 6 × Fin 2) : tip z≠v := (Finset.mem_erase.mp (mem z.1 z.2)).1
  have inj : Function.Injective tip := by
    rintro ⟨j,a⟩ ⟨k,b⟩ eq
    by_cases jk : j=k
    · subst k
      exact Prod.ext rfl ((pick j).injective (Subtype.ext eq))
    · have lines : (line j).val≠(line k).val := fun h => jk (line.injective (Subtype.ext h))
      have dis := disj (line j).property (line k).property lines
      exact False.elim (Finset.disjoint_left.mp dis (mem j a) (eq.symm ▸ mem k b))
  let fn : Fin 13 → Fin 13 := Fin.lastCases v (fun t : Fin 12 => tip ((@finProdFinEquiv 6 2).symm t))
  have endVal : fn (Fin.last 12)=v := Fin.lastCases_last
  have other (t : Fin 12) : fn t.castSucc = tip ((@finProdFinEquiv 6 2).symm t) := Fin.lastCases_castSucc _
  have one : Function.Injective fn := by
    intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => intro _; rfl
      | cast y => intro eq; exact False.elim (diff _ ((other y).symm.trans (eq.symm.trans endVal)))
    | cast x =>
      induction y using Fin.lastCases with
      | last => intro eq; exact False.elim (diff _ ((other x).symm.trans (eq.trans endVal)))
      | cast y =>
        intro eq
        exact congrArg Fin.castSucc ((@finProdFinEquiv 6 2).symm.injective
          (inj ((other x).symm.trans (eq.trans (other y)))))
  let coords : Fin 13 ≃ Fin 13 := Equiv.ofBijective fn one.bijective_of_finite
  have center : coords (Fin.last 12)=v := endVal
  have tipVal (j : Fin 6) (t : Fin 2) : coords ((@finProdFinEquiv 6 2) (j,t)).castSucc=tip (j,t) := by
    change fn _=_
    rw [other,Equiv.symm_apply_apply]
  have mapped (j : Fin 6) : ((line j).val.map coords.symm.toEmbedding) = canonicalTriple j := by
    ext x
    rw [Finset.mem_map_equiv]
    change coords x∈(line j).val ↔ x∈canonicalTriple j
    constructor
    · intro hx
      by_cases h : coords x=v
      · have : x=Fin.last 12 := coords.injective (h.trans center.symm)
        simp [canonicalTriple,this]
      · have hx' : coords x∈(line j).val.erase v := Finset.mem_erase.mpr ⟨h,hx⟩
        obtain ⟨t,ht⟩ := (pick j).surjective (⟨coords x,hx'⟩ : (line j).val.erase v)
        have eq := coords.injective ((tipVal j t).trans (congrArg Subtype.val ht))
        have choices : t=0 ∨ t=1 := by omega
        rcases choices with choice|choice <;> subst t <;> simp [canonicalTriple,←eq]
    · intro hx
      simp only [canonicalTriple,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with yes|yes|yes
      · rw [yes,center]
        exact hub _ (line j).property
      · rw [yes,tipVal]
        exact Finset.mem_of_mem_erase (mem j 0)
      · rw [yes,tipVal]
        exact Finset.mem_of_mem_erase (mem j 1)
  refine ⟨coords.symm,?_⟩
  ext a
  constructor
  · rintro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj⟩ := line.surjective (⟨b,hb⟩ : S)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(mapped j).symm.trans
      (congrArg (fun z : S => z.val.map coords.symm.toEmbedding) hj)⟩
  · intro ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨(line j).val,(line j).property,mapped j⟩

end E19FullSupport


/- Pulling an explicit coloring of a canonical block family back to a finite linear space. -/
namespace E19Certificate

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def large (L : Family) : Family := L.filter fun b => 3 ≤ b.card

/-- Add every two-point block that is not covered by a large line. -/
def completion (S : Family) : Family :=
  S ∪ Finset.univ.filter (fun b : Block => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)

private theorem mem_large {L : Family} {a : Block} :
    a ∈ large L ↔ a ∈ L ∧ 3 ≤ a.card := Finset.mem_filter

private theorem clash {L : Family}
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L) (two : a.card = 2)
    (big : 3 ≤ b.card) : ¬ a ⊆ b := by
  intro sub
  have ne : a ≠ b := by
    intro eq
    rw [eq] at two
    omega
  have bound := linear a ha b hb ne
  rw [Finset.inter_eq_left.mpr sub,two] at bound
  omega

theorem completion_large {L : Family}
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    completion (large L) = L := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_large.mp h).1
    obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
    obtain ⟨b,hb,hi,hj⟩ := cover i j ne
    have sub : a ⊆ b := by
      rw [eq]
      exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    by_cases big : 3 ≤ b.card
    · exact False.elim (free b (mem_large.mpr ⟨hb,big⟩) sub)
    · have same : a = b := Finset.eq_of_subset_of_card_le sub (by omega)
      exact same.symm ▸ hb
  · intro ha
    by_cases big : 3 ≤ a.card
    · exact Finset.mem_union_left _ (mem_large.mpr ⟨ha,big⟩)
    · have lo := minimum a ha
      have two : a.card = 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,fun b hb =>
        clash linear ha (mem_large.mp hb).1 two (mem_large.mp hb).2⟩

private theorem reflects_subset (e : Point ↪ Point) {a b : Block}
    (h : a.map e ⊆ b.map e) : a ⊆ b := by
  intro v hv
  have image : e v ∈ b.map e := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp image
  exact e.injective eq ▸ hw

theorem mapped_mem (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Block} (ha : a ∈ L) : a.map e ∈ completion S := by
  classical
  subst S
  by_cases big : 3 ≤ a.card
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,mem_large.mpr ⟨ha,big⟩,rfl⟩)
  · have lo := minimum a ha
    have two : a.card = 2 := by omega
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using two
    · intro u hu sub
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact clash linear ha (mem_large.mp hv).1 two (mem_large.mp hv).2 (reflects_subset e sub)

def decode (mask : ℕ) : Block := Finset.univ.filter fun v : Point => mask.testBit v.val

/-- Coverage is tested only on the supplied large lines and at most 78 unordered pairs. -/
theorem cover_completion {k : ℕ} {S : Family} (rows : Finset (ℕ × Fin k))
    (big : ∀ b ∈ S, ∃ t ∈ rows, decode t.1 = b)
    (pairs : ∀ i j : Point, i < j → (∀ a ∈ S, ¬ ({i,j} : Block) ⊆ a) →
      ∃ t ∈ rows, decode t.1 = {i,j}) :
    ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b := by
  intro b hb
  rcases Finset.mem_union.mp hb with h | h
  · exact big b h
  obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pairs i j lt free
  · have swap : ({j,i} : Block) = {i,j} := Finset.pair_comm _ _
    obtain ⟨t,ht,eq⟩ := pairs j i gt (by rwa [swap])
    exact ⟨t,ht,eq.trans swap⟩

/-- The table need only cover each block; the proof never assumes that masks or rows are unique. -/
theorem color_of_table {k : ℕ} (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (rows : Finset (ℕ × Fin k))
    (covered : ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b)
    (sound : ∀ t ∈ rows, ∀ u ∈ rows, t.2 = u.2 → t.1 ≠ u.1 →
      Disjoint (decode t.1) (decode u.1)) :
    ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have rep (A : L) := covered (A.val.map e) (mapped_mem e form minimum linear A.property)
  let row (A : L) := Classical.choose (rep A)
  have spec (A : L) : row A ∈ rows ∧ decode (row A).1 = A.val.map e :=
    Classical.choose_spec (rep A)
  refine ⟨fun A => (row A).2,?_⟩
  intro A B different meet sameColor
  have differentKeys : (row A).1 ≠ (row B).1 := by
    intro eq
    have sameMap := (spec A).2.symm.trans ((congrArg decode eq).trans (spec B).2)
    exact different (Subtype.ext (le_antisymm
      (reflects_subset e sameMap.le) (reflects_subset e sameMap.ge)))
  have dis := sound _ (spec A).1 _ (spec B).1 sameColor differentKeys
  rw [(spec A).2,(spec B).2] at dis
  obtain ⟨v,hv⟩ := meet
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
  exact Finset.disjoint_left.mp dis (Finset.mem_map.mpr ⟨v,ha,rfl⟩)
    (Finset.mem_map.mpr ⟨v,hb,rfl⟩)

end E19Certificate

/- Soundness of the concrete low-bit mask and color tables used for the Fin 13 leaf. -/
namespace E19MaskTable
open E19Certificate

def largeOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeMasks.all fun m => (table.map Prod.fst).contains m

def pairsOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2 ^ i + 2 ^ j
    largeMasks.any (fun m => (m &&& edge) == edge) || (table.map Prod.fst).contains edge

def validOK (limit : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0

def tableOK (limit : ℕ) (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeOK largeMasks table && pairsOK largeMasks table && validOK limit table

def canon (largeMasks : List ℕ) : Family := (largeMasks.map decode).toFinset

private def entry (t : ℕ × ℕ) : ℕ × Fin 11 := (t.1,⟨t.2 % 11,Nat.mod_lt _ (by decide)⟩)

private theorem decode_and (m n : ℕ) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp [decode,Nat.testBit_and]

private theorem decode_pair (i j : Point) (ij : i < j) :
    decode (2^j.val + 2^i.val) = {i,j} := by
  have allPairs : ∀ a b : Fin 13, a < b → decode (2^b.val + 2^a.val) = {a,b} := by decide +kernel
  exact allPairs i j ij

theorem table_sound (limit : ℕ) (cap : limit ≤ 11) (masks : List ℕ) (table : List (ℕ × ℕ))
    (checked : tableOK limit masks table = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon masks)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have good : largeOK masks table = true ∧ pairsOK masks table = true ∧
      validOK limit table = true := by
    simpa only [tableOK,Bool.and_eq_true,and_assoc] using checked
  let rows := (table.map entry).toFinset
  have lookup (m : ℕ) (hm : m ∈ table.map Prod.fst) : ∃ t ∈ rows, decode t.1 = decode m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨entry t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have fact (a : ℕ × ℕ) (ha : a ∈ table) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good.2.2 a ha)
  apply color_of_table e form minimum linear rows
  · apply cover_completion
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact lookup _ (List.contains_iff_mem.mp (List.all_eq_true.mp good.1 m hm))
    · intro i j ij free
      let edge := 2^j.val + 2^i.val
      have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2.1 j.val
        (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr ij)
      rcases Bool.or_eq_true_iff.mp pair with inside | used
      · obtain ⟨m,hm,hme⟩ := List.any_eq_true.mp inside
        have me : m &&& edge = edge := beq_iff_eq.mp hme
        have inclusion := decode_and m edge
        rw [me] at inclusion
        have largeLine : decode m ∈ canon masks :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
        apply False.elim (free (decode m) largeLine ?_)
        rw [←decode_pair i j ij]
        intro v hv
        exact (Finset.mem_inter.mp (inclusion ▸ hv)).1
      · obtain ⟨t,ht,eq⟩ := lookup edge (List.contains_iff_mem.mp used)
        exact ⟨t,ht,eq.trans (decode_pair i j ij)⟩
  · intro t ht u hu same different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have lowA : a.2 < 11 := (of_decide_eq_true (fact a ha).1).trans_le cap
    have lowB : b.2 < 11 := (of_decide_eq_true (fact b hb).1).trans_le cap
    have rawEq := congrArg Fin.val same
    change a.2 % 11 = b.2 % 11 at rawEq
    rw [Nat.mod_eq_of_lt lowA,Nat.mod_eq_of_lt lowB] at rawEq
    have neq : a.1 ≠ b.1 := different
    have ok := List.all_eq_true.mp (fact a ha).2 b hb
    have zero : a.1 &&& b.1 = 0 := by
      simpa [neq,rawEq] using ok
    have dis := decode_and a.1 b.1
    rw [zero] at dis
    have empty : decode 0 = ∅ := by ext v; simp [decode]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have mem : v ∈ decode a.1 ∩ decode b.1 := Finset.mem_inter.mpr ⟨hva,hvb⟩
    rw [←dis,empty] at mem
    exact Finset.notMem_empty v mem

end E19MaskTable

namespace E19FullSupport
open E19Certificate

private def spokeMasks : List ℕ := [4099,4108,4144,4288,4864,7168]

def pencilSpokes : Family := E19MaskTable.canon spokeMasks

private def spokeColors : List (ℕ × ℕ) :=
  [(4099,1), (4108,5), (4144,4), (4288,2), (4864,6), (7168,8), (5,2), (6,3), (9,3), (10,4), (17,10), (18,0), (20,1), (24,2), (33,5), (34,6), (36,7), (40,8), (65,6), (66,7), (68,8), (72,9), (80,5), (96,0), (129,7), (130,8), (132,9), (136,10), (144,6), (160,1), (257,8), (258,9), (260,10), (264,0), (272,7), (288,2), (320,3), (384,4), (513,9), (514,10), (516,0), (520,1), (528,8), (544,3), (576,4), (640,5), (1025,4), (1026,5), (1028,6), (1032,7), (1040,3), (1056,9), (1088,10), (1152,0), (1280,1), (1536,2), (2049,0), (2050,2), (2052,4), (2056,6), (2064,9), (2080,10), (2112,1), (2176,3), (2304,5), (2560,7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem spokeColors_checked : E19MaskTable.tableOK 11 spokeMasks spokeColors=true := by
  decide +kernel

theorem pencil_coloring (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = pencilSpokes)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1) :
    ∃ c : L → Fin 11,∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B :=
  E19MaskTable.table_sound 11 (by decide) spokeMasks spokeColors
    spokeColors_checked e form minimum linear

end E19FullSupport

namespace E19PencilFinset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem masks_eq_spokes :
    ([4099,4108,4144,4288,4864,7168].map (fun m : Nat =>
      (Finset.univ : Finset (Fin 13)).filter (fun v => m.testBit v.val))).toFinset =
      (Finset.univ : Finset (Fin 6)).image (fun j : Fin 6 =>
        ({Fin.last 12, ((@finProdFinEquiv 6 2) (j,(0 : Fin 2))).castSucc,
          ((@finProdFinEquiv 6 2) (j,(1 : Fin 2))).castSucc} : Finset (Fin 13))) := by
  decide +kernel

end E19PencilFinset

theorem E19FullSupport.eleven_colors_of_six (L : E19Certificate.Family)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Fin 13,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (total : 55≤L.card) (six : (E19Certificate.large L).card=6)
    (sizes : ∀ a∈L,a.card≤5)
    (hard : ¬∃ c : E19Certificate.large L → Fin 5,∀ a b : E19Certificate.large L,
      a≠b → (a.val∩b.val).Nonempty → c a≠c b)
    (fullSupport : ((E19Certificate.large L).biUnion id).card=13) :
    ∃ c : L → Fin 11,∀ a b : L,a≠b → (a.val∩b.val).Nonempty → c a≠c b := by
  classical
  let S := L.filter (fun a => 3≤a.card)
  have subsetL : S⊆L := Finset.filter_subset _ _
  have big : ∀ a∈S,3≤a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have restrictLin : ∀ a∈S,∀ b∈S,a≠b → (a∩b).card≤1 :=
    fun a ha b hb => linear a (subsetL ha) b (subsetL hb)
  have incidence := E19PairBudget.six_size_sum S
    (fun a ha => ⟨big a ha,sizes a (subsetL ha)⟩) six
    (E19PairBudget.budget_23 L minimum linear cover total)
  have clique := E19FullSupport.six_clique S six hard
  obtain ⟨v,hub⟩ := E19FullSupport.six_concurrent S six restrictLin clique fullSupport incidence
  have two := E19FullSupport.two_tips S six v restrictLin hub big
  obtain ⟨e,coords⟩ := E19FullSupport.pencil_coordinates S six v hub two
    (E19FullSupport.erased_pairwise S v restrictLin hub)
  apply E19FullSupport.pencil_coloring e.toEmbedding _ minimum linear
  exact coords.trans E19PencilFinset.masks_eq_spokes.symm


namespace E19PencilDegree

/-- At a point on exactly one large line, every point outside that line
gives a different ordinary line through the point. -/
theorem single_large_line_bound {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (a : Finset V) (ha : a∈L) (big : 3≤a.card)
    (u : V) (hu : u∈a)
    (solo : ∀ b∈L,u∈b → 3≤b.card → b=a)
    (cover : ∀ i j : V,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) :
    Fintype.card V-a.card+1≤k := by
  classical
  let outside : Finset V := aᶜ
  have absent (x : ↥outside) : x.val∉a := Finset.mem_compl.mp x.property
  have unequal (x : ↥outside) : u≠x.val := fun h=>absent x (h ▸ hu)
  have pair_mem (x : ↥outside) : ({u,x.val} : Finset V)∈L := by
    obtain ⟨b,hb,ub,xb⟩:=cover u x.val (unequal x)
    have sub : ({u,x.val} : Finset V)⊆b :=
      Finset.insert_subset_iff.mpr ⟨ub,Finset.singleton_subset_iff.mpr xb⟩
    have tiny : b.card≤2 := by
      by_contra! h
      exact absent x (solo b hb ub h ▸ xb)
    have eq : ({u,x.val} : Finset V)=b :=
      Finset.eq_of_subset_of_card_le sub (by simpa only [Finset.card_pair (unequal x)] using tiny)
    exact eq.symm ▸ hb
  have big_ne (x : ↥outside) : a≠({u,x.val} : Finset V) := by
    intro h
    have size:=congrArg Finset.card h
    rw [Finset.card_pair (unequal x)] at size
    omega
  let line : Option (↥outside) → L
    | none => ⟨a,ha⟩
    | some x => ⟨{u,x.val},pair_mem x⟩
  have different : Function.Injective line := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some y => exact False.elim (big_ne y (congrArg Subtype.val h))
    | some x =>
      cases j with
      | none => exact False.elim (big_ne x (congrArg Subtype.val h.symm))
      | some y =>
        have e : ({u,x.val} : Finset V)={u,y.val} := congrArg Subtype.val h
        have hx : x.val∈({u,y.val} : Finset V) := e ▸ (by simp : x.val∈({u,x.val} : Finset V))
        rcases Finset.mem_insert.mp hx with eq | eq
        · exact False.elim (unequal x eq.symm)
        · exact congrArg some (Subtype.ext (Finset.mem_singleton.mp eq))
  have through (i : Option (↥outside)) : u∈(line i).val := by
    cases i with
    | none => exact hu
    | some x => exact Finset.mem_insert_self _ _
  have injects : Function.Injective (fun i=>c (line i)) := by
    intro i j h
    by_contra diff
    exact proper _ _ (fun eq=>diff (different eq))
      ⟨u,Finset.mem_inter.mpr ⟨through i,through j⟩⟩ h
  have bound:=Fintype.card_le_of_injective _ injects
  simpa only [Fintype.card_option,Fintype.card_coe,outside,Finset.card_compl,Fintype.card_fin] using bound

/-- Linearity turns the pencil hypothesis into the unique-large-line
hypothesis at any tip distinct from the hub. -/
theorem pencil_tip_bound {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (a : Finset V) (ha : a∈L) (big : 3≤a.card)
    (v u : V) (tip : u∈a) (distinct : u≠v)
    (hub : ∀ b∈L,3≤b.card → v∈b)
    (linear : ∀ b∈L,∀ d∈L,b≠d → (b∩d).card≤1)
    (cover : ∀ i j : V,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) :
    Fintype.card V-a.card+1≤k := by
  apply single_large_line_bound L a ha big u tip _ cover k c proper
  intro b hb ub large
  by_contra ne
  exact distinct (Finset.card_le_one.mp (linear b hb a ha ne)
    u (Finset.mem_inter.mpr ⟨ub,tip⟩)
    v (Finset.mem_inter.mpr ⟨hub b hb large,hub a ha big⟩))

/-- Every physical thirteen-point pencil of six triples needs eleven
colors, regardless of how its points and lines are named. -/
theorem six_pencil_needs_eleven (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (six : (L.filter (fun b=>3≤b.card)).card=6)
    (hub : ∀ b∈L.filter (fun b=>3≤b.card),v∈b)
    (two : ∀ b∈L.filter (fun b=>3≤b.card),(b.erase v).card=2)
    (linear : ∀ b∈L,∀ d∈L,b≠d → (b∩d).card≤1)
    (cover : ∀ i j : Fin 13,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) : 11≤k := by
  classical
  have positive : 0<(L.filter (fun b=>3≤b.card)).card := by omega
  obtain ⟨a,ha⟩:=Finset.card_pos.mp positive
  have tips:=two a ha
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0<(a.erase v).card by omega)
  have size : a.card=3 := by
    rw [Finset.card_erase_of_mem (hub a ha)] at tips
    omega
  have actual:=pencil_tip_bound L a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 v u
    (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
    (fun b hb large=>hub b (Finset.mem_filter.mpr ⟨hb,large⟩)) linear cover k c proper
  simpa only [Fintype.card_fin,size] using actual

end E19PencilDegree

theorem E19FullSupport.exactly_eleven_of_six (L : E19Certificate.Family)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Fin 13,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (total : 55≤L.card) (six : (E19Certificate.large L).card=6)
    (sizes : ∀ a∈L,a.card≤5)
    (hard : ¬∃ c : E19Certificate.large L → Fin 5,∀ a b : E19Certificate.large L,
      a≠b → (a.val∩b.val).Nonempty → c a≠c b)
    (fullSupport : ((E19Certificate.large L).biUnion id).card=13) :
    (∃ c : L → Fin 11,∀ a b : L,a≠b → (a.val∩b.val).Nonempty → c a≠c b) ∧
    (∀ k : Nat,∀ c : L → Fin k,
      (∀ a b : L,a≠b → (a.val∩b.val).Nonempty → c a≠c b) → 11≤k) := by
  classical
  refine ⟨E19FullSupport.eleven_colors_of_six L minimum linear cover total six sizes hard fullSupport,?_⟩
  intro k c proper
  let S := L.filter (fun a => 3≤a.card)
  have subsetL : S⊆L := Finset.filter_subset _ _
  have big : ∀ a∈S,3≤a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have restrictLin : ∀ a∈S,∀ b∈S,a≠b → (a∩b).card≤1 :=
    fun a ha b hb => linear a (subsetL ha) b (subsetL hb)
  have incidence := E19PairBudget.six_size_sum S
    (fun a ha => ⟨big a ha,sizes a (subsetL ha)⟩) six
    (E19PairBudget.budget_23 L minimum linear cover total)
  have clique := E19FullSupport.six_clique S six hard
  obtain ⟨v,hub⟩ := E19FullSupport.six_concurrent S six restrictLin clique fullSupport incidence
  have two := E19FullSupport.two_tips S six v restrictLin hub big
  exact E19PencilDegree.six_pencil_needs_eleven L v six hub two linear cover k c proper

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro L minimum linear cover total six sizes hard fullSupport
  obtain ⟨c,proper⟩:=E19FullSupport.eleven_colors_of_six L minimum linear cover
    total six sizes hard fullSupport
  let larger (i : Fin 11) : Fin 13 := ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
  refine ⟨fun a=>larger (c a),?_⟩
  intro a b different meet equality
  exact proper a b different meet (Fin.ext (congrArg Fin.val equality))
