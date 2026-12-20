import ForbiddenMatchingObstruction

/-! Realize the sharp forbidden-matching obstruction above any prescribed finite
Sidon prefix. The upper and lower sum bands are explicitly separated. -/

namespace DenseSidon.Blocks

open DenseSidon.Greedy

/-- For any `k`, an upper block of `2*C(m,2)+k` points can force exactly
`C(m,2)` deletions. It can be placed arbitrarily far above the prefix. -/
theorem separated_sidon_matching_obstruction (P : Finset ℕ)
    (ps : Sidon (fun z => z∈P)) (k floor : ℕ) :
    ∃ (U : Finset ℕ) (lo hi : ℕ), Sidon (fun z => z∈U) ∧
      U.card=2*P.card.choose 2+k ∧ floor<lo ∧
      (∀z∈U, lo≤z ∧ z≤hi) ∧ P.sup id+P.sup id<lo ∧ P.sup id+hi<lo+lo ∧
      (∀R⊆U, Sidon (fun z => z∈P ∨ z∈R) → R.card≤P.card.choose 2+k) ∧
      ∃R⊆U, Sidon (fun z => z∈P ∨ z∈R) ∧ R.card=P.card.choose 2+k := by
  classical
  have pos (t : ℕ) (ht : t∈differenceSet P) : 0<t := by
    obtain ⟨a,b,_,_,ab,ep⟩ := (mem_differenceSet P t).mp ht
    omega
  obtain ⟨Q,qs,qcard,cap,_⟩ := sharp_forbidden_difference_matching (differenceSet P) pos k
  have dc := differenceSet_card_of_sidon P ps
  let H := P.sup id
  let M := Q.sup id
  let x := 2*(H+M+floor+1)
  let e : ℕ ↪ ℕ := ⟨fun z => x+z, by intro a b eq; omega⟩
  let U := Q.map e
  have ep (a : ℕ) : e a = x+a := rfl
  have xb : x=2*(H+M+floor+1) := rfl
  have bp {a : ℕ} (h : a∈P) : a≤H := Finset.le_sup (f:=id) h
  have bq {a : ℕ} (h : a∈Q) : a≤M := Finset.le_sup (f:=id) h
  have bounds {a : ℕ} (h : a∈U) : x≤a ∧ a≤x+M := by
    obtain ⟨u,hu,eu⟩ := Finset.mem_map.mp h
    have := ep u
    have := bq hu
    omega
  have us : Sidon (fun z => z∈U) := by
    intro a b c d ha hb hc hd eq
    obtain ⟨a',ma,ea⟩ := Finset.mem_map.mp ha
    obtain ⟨b',mb,eb⟩ := Finset.mem_map.mp hb
    obtain ⟨c',mc,ec⟩ := Finset.mem_map.mp hc
    obtain ⟨d',md,ed⟩ := Finset.mem_map.mp hd
    simp only [ep] at ea eb ec ed
    have old : a'+b'=c'+d' := by omega
    rcases qs _ _ _ _ ma mb mc md old with h|h <;> omega
  have upper (R : Finset ℕ) (sub : R⊆U) (union : Sidon (fun z => z∈P ∨ z∈R)) :
      R.card ≤ P.card.choose 2+k := by
    let T := Q.filter (fun z => e z∈R)
    have mapped : T.map e = R := by
      ext z
      constructor
      · intro hz
        obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hz
        exact eq ▸ (Finset.mem_filter.mp hu).2
      · intro hz
        obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp (sub hz)
        exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,eq.symm ▸ hz⟩,eq⟩
    have tc : T.card=R.card := by simpa using congrArg Finset.card mapped
    have good (t : ℕ) (ht : t∈differenceSet P) :
        ¬positiveDifference (fun z => z∈T) t := by
      rintro ⟨u,v,hu,hv,uv,eq⟩
      obtain ⟨a,b,ma,mb,ab,eq'⟩ := (mem_differenceSet P t).mp ht
      have ru : e u∈R := (Finset.mem_filter.mp hu).2
      have rv : e v∈R := (Finset.mem_filter.mp hv).2
      have collision : a + e v = b + e u := by rw [ep,ep]; omega
      have other := union a (e v) b (e u) (Or.inl ma) (Or.inr rv) (Or.inl mb) (Or.inr ru) collision
      have low := bp ma
      have high := (bounds (sub ru)).1
      rcases other with same|swapped <;> omega
    have card := cap T (Finset.filter_subset _ _) good
    omega
  have band1 : H+H < 0+x := by omega
  have band2 : H+(x+M) < x+x := by omega
  obtain ⟨R,sub,kept,union⟩ := glue_after_pruning_differences P U ps us
    (fun a ma => ⟨Nat.zero_le a,bp ma⟩) (fun _ ma => bounds ma) band1 band2
  have uc : U.card = 2*P.card.choose 2+k := by simpa [U,dc] using qcard
  have max := upper R sub union
  exact ⟨U,x,x+M,us,uc,by omega,fun _ h => bounds h,by omega,band2,upper,R,sub,union,by omega⟩

/-- A genuine upper Sidon block of `m²+C(m,2)−1` points can force the best
compatible subset below `m²` for every nonempty finite Sidon prefix. -/
theorem separated_one_short_of_square (P : Finset ℕ)
    (ps : Sidon (fun z => z∈P)) (nonempty : 0<P.card) (floor : ℕ) :
    ∃ (U : Finset ℕ) (lo hi : ℕ), Sidon (fun z => z∈U) ∧
      U.card+1=P.card*P.card+P.card.choose 2 ∧ floor<lo ∧
      (∀z∈U, lo≤z ∧ z≤hi) ∧ P.sup id+P.sup id<lo ∧ P.sup id+hi<lo+lo ∧
      (∀R⊆U, Sidon (fun z => z∈P ∨ z∈R) → R.card<P.card*P.card) ∧
      ∃R⊆U, Sidon (fun z => z∈P ∨ z∈R) ∧ R.card+1=P.card*P.card := by
  have strict : P.card.choose 2 < P.card*P.card := calc
    P.card.choose 2 = (P.card*(P.card-1))/2 := Nat.choose_two_right _
    _ ≤ P.card*(P.card-1) := Nat.div_le_self _ _
    _ < P.card*P.card := Nat.mul_lt_mul_of_pos_left (by omega) nonempty
  let k := P.card*P.card-P.card.choose 2-1
  have amount : P.card.choose 2 + k + 1 = P.card*P.card := by dsimp [k]; omega
  obtain ⟨U,lo,hi,us,uc,lf,bounds,b1,b2,top,R,sub,un,c⟩ :=
    separated_sidon_matching_obstruction P ps k floor
  refine ⟨U,lo,hi,us,by omega,lf,bounds,b1,b2,?_,R,sub,un,by omega⟩
  intro S hS hs
  have := top S hS hs
  omega

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.separated_sidon_matching_obstruction
#print axioms DenseSidon.Blocks.separated_one_short_of_square
