import ForbiddenDifferenceDeletion
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply Turán's theorem to the compatibility graph of the new Sidon block.
Each forbidden difference eliminates at most one edge. This gives an especially
efficient extension when the desired square root is small compared with the
old block size. -/

namespace DenseSidon.Blocks

open DenseSidon.Greedy
open scoped Classical

private theorem twice_choose_add (n : ℕ) : 2*n.choose 2+n=n*n := by
  by_cases nz : n=0
  · simp [nz]
  have tw : 2*n.choose 2=n*(n-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  rw [tw]
  calc
    n*(n-1)+n = n*(n-1+1) := by ring
    _ = n*n := by rw [Nat.sub_add_cancel (show 1≤n by omega)]

/-- Some D-avoiding subset R of a finite Sidon block Q has
`|Q|² ≤ |R| (|Q|+2|D|)`. This is the average-degree independent-set bound,
proved using the exact Turán theorem for the complementary compatibility graph. -/
theorem turan_forbidden_difference_subset (Q D : Finset ℕ)
    (qs : Sidon (fun z => z∈Q)) :
    ∃ R : Finset ℕ, R⊆Q ∧ (∀t∈D, ¬positiveDifference (fun z => z∈R) t) ∧
      Q.card*Q.card ≤ R.card*(Q.card+2*D.card) := by
  classical
  by_cases zero : Q.card=0
  · refine ⟨∅,Finset.empty_subset _,?_,by simp [zero]⟩
    rintro _ _ ⟨a,b,ha,_,_,_⟩
    simp at ha
  let V := {z // z∈Q}
  let delta (p : V×V) := (p.2 : ℕ) - (p.1 : ℕ)
  let rel (a b : V) := a<b ∧ delta (a,b)∉D
  let G : SimpleGraph V := SimpleGraph.fromRel rel
  let pairs := ((Finset.univ : Finset V).product Finset.univ).filter (fun ab => ab.1<ab.2)
  let B := pairs.filter (fun ab => delta ab∈D)
  let A := pairs.filter (fun ab => delta ab∉D)
  have ord {p : V×V} (hp : p∈pairs) : p.1<p.2 := (Finset.mem_filter.mp hp).2
  have bad : B.card≤D.card := Finset.card_le_card_of_injOn delta
    (by intro p hp; exact (Finset.mem_filter.mp hp).2) (by
      intro p hp q hq eq
      have op := ord (Finset.mem_filter.mp hp).1
      have oq := ord (Finset.mem_filter.mp hq).1
      have same := (sidon_iff_unique_positive_differences _).mp qs _ _ _ _
        p.1.property p.2.property q.1.property q.2.property op oq eq
      exact Prod.ext (Subtype.ext same.1) (Subtype.ext same.2))
  let pairCode (p : V×V) : Sym2 V := Sym2.mk p.1 p.2
  have good : A.card ≤ G.edgeFinset.card := Finset.card_le_card_of_injOn pairCode
    (by
      intro p hp
      obtain ⟨order,safe⟩ := Finset.mem_filter.mp hp
      have inc := ord order
      exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr
        ((SimpleGraph.fromRel_adj rel _ _).mpr ⟨ne_of_lt inc,Or.inl ⟨inc,safe⟩⟩))) (by
      intro p hp q hq eq
      have op := ord (Finset.mem_filter.mp hp).1
      have oq := ord (Finset.mem_filter.mp hq).1
      rcases Sym2.mk_eq_mk_iff.mp eq with same|reverse
      · exact same
      · subst p
        exact (lt_asymm oq op).elim)
  have cn : Fintype.card V=Q.card := Fintype.card_coe Q
  have allpairs : pairs.card=Q.card.choose 2 := by
    simpa [pairs,cn] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset V)))
  have cover : Q.card.choose 2 ≤ G.edgeFinset.card+D.card := by
    have split : B.card+A.card=pairs.card := Finset.card_filter_add_card_filter_not _ _
    omega
  let r := G.cliqueNum
  have free : G.CliqueFree (r+1) := by
    intro W hW
    have h1 := hW.isClique.card_le_cliqueNum
    have h2 := hW.card_eq
    change W.card≤r at h1
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<Q.card by omega)
  let v : V := ⟨q,hq⟩
  have singleton : G.IsClique (({v} : Finset V) : Set V) := by simp
  have rp : 1≤r := by simpa [r] using singleton.card_le_cliqueNum
  have t1 : G.edgeFinset.card ≤ (SimpleGraph.turanGraph Q.card r).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    simpa only [cn] using free.card_edgeFinset_le
  have t2 : 2*r*G.edgeFinset.card ≤ (r-1)*Q.card^2 := (Nat.mul_le_mul_left _ t1).trans
    (SimpleGraph.mul_card_edgeFinset_turanGraph_le (n:=Q.card) (r:=r))
  have scaled := Nat.mul_le_mul_left (2*r) cover
  have restore : (r-1)*Q.card^2+Q.card^2 = r*Q.card^2 := calc
    _ = (r-1+1)*Q.card^2 := by ring
    _ = r*Q.card^2 := by rw [Nat.sub_add_cancel rp]
  have counted : 2*r*Q.card.choose 2+r*Q.card = r*(Q.card*Q.card) := calc
    _ = r*(2*Q.card.choose 2+Q.card) := by ring
    _ = _ := by rw [twice_choose_add]
  have peak : Q.card*Q.card ≤ r*(Q.card+2*D.card) := by
    nlinarith only [scaled,t2,restore,counted]
  obtain ⟨W,hW⟩ := G.exists_isNClique_cliqueNum
  let f : V ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let R := W.map f
  have sub : R⊆Q := by
    rintro a ha
    obtain ⟨p,_,he⟩ := Finset.mem_map.mp ha
    exact he ▸ p.property
  have size : R.card=r := by simpa [R,r] using hW.card_eq
  refine ⟨R,sub,?_,by rwa [size]⟩
  rintro t ht ⟨a,b,ha,hb,ab,d⟩
  obtain ⟨u,hu,eu⟩ := Finset.mem_map.mp ha
  obtain ⟨v,hv,ev⟩ := Finset.mem_map.mp hb
  change (u : ℕ)=a at eu
  change (v : ℕ)=b at ev
  have uv : u<v := by change (u : ℕ)<(v : ℕ); omega
  have adj := hW.isClique hu hv (ne_of_lt uv)
  rcases ((SimpleGraph.fromRel_adj rel u v).mp adj).2 with forward|back
  · have eq : delta (u,v)=t := by change (v : ℕ)-(u : ℕ)=t; omega
    exact forward.2 (eq.symm ▸ ht)
  · exact (lt_asymm uv back.1).elim

/-- For a prefix of size m, `s*(m+s-1)` upper points suffice to keep s²,
which has leading constant one when s is small relative to m. -/
theorem glue_square_turan (P Q : Finset ℕ) {lo hi lo' hi' s : ℕ}
    (ps : Sidon (fun z => z∈P)) (qs : Sidon (fun z => z∈Q))
    (old : ∀z∈P, lo≤z ∧ z≤hi) (new : ∀z∈Q, lo'≤z ∧ z≤hi')
    (gap1 : hi+hi<lo+lo') (gap2 : hi+hi'<lo'+lo')
    (pos : 1≤s) (pm : 1≤P.card) (space : s*(P.card+s-1)≤Q.card) :
    ∃ R : Finset ℕ, R⊆Q ∧ s*s≤R.card ∧ Sidon (fun z => z∈P ∨ z∈R) := by
  obtain ⟨R,sub,avoid,cap⟩ := turan_forbidden_difference_subset Q (differenceSet P) qs
  rw [differenceSet_card_of_sidon P ps] at cap
  have rs : Sidon (fun z => z∈R) := by
    intro a b c d ha hb hc hd
    exact qs _ _ _ _ (sub ha) (sub hb) (sub hc) (sub hd)
  have joined := sidon_union_of_separated_sum_bands ps rs old
    (fun z hz => new z (sub hz)) gap1 gap2
    (fun t low high => avoid t ((mem_differenceSet P t).mpr low) high)
  have mm : P.card+s-1=P.card-1+s := by omega
  have mul : s*(P.card-1+s)=s*(P.card-1)+s*s := by ring
  have a : s*P.card ≤ Q.card := by
    have mon := Nat.mul_le_mul_left s (show P.card≤P.card+s-1 by omega)
    exact mon.trans space
  have b : s*(P.card-1) ≤ Q.card-s*s := by rw [mm,mul] at space; omega
  have sqfit : s*s ≤ Q.card := by rw [mm,mul] at space; omega
  have tw : 2*P.card.choose 2=P.card*(P.card-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
  have e : s*s*(2*P.card.choose 2) ≤ Q.card*(Q.card-s*s) := calc
    _ = (s*P.card)*(s*(P.card-1)) := by rw [tw]; ring
    _ ≤ _ := Nat.mul_le_mul a b
  have eq : Q.card*(Q.card-s*s)+s*s*Q.card=Q.card*Q.card := calc
    _ = Q.card*(Q.card-s*s+s*s) := by ring
    _ = Q.card*Q.card := by rw [Nat.sub_add_cancel sqfit]
  have fits : s*s*(Q.card+2*P.card.choose 2) ≤ Q.card*Q.card := by nlinarith only [e,eq]
  have den : 0<Q.card+2*P.card.choose 2 := by
    have := Nat.mul_pos (show 0<s by omega) (show 0<P.card by omega)
    omega
  refine ⟨R,sub,?_,joined⟩
  by_contra! h
  exact (not_lt_of_ge (fits.trans cap)) (Nat.mul_lt_mul_of_pos_right h den)

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.turan_forbidden_difference_subset
#print axioms DenseSidon.Blocks.glue_square_turan
