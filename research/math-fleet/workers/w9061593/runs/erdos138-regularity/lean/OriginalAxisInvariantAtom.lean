import PeelThinOriginalLines

namespace OMA.OriginalRectangleMass
open Finset Classical
open scoped BigOperators

/-- From one actual origin, successively vary the coordinates inside a
minimum-degree set. At step i the new lines are disjoint: all previous
origins still have the same i-coordinate. Every generated origin keeps
the genuine label of the initial origin. -/
theorem branch_thick_original_lines {I G V : Type*} [Fintype I] [DecidableEq I]
    (R : Finset (I → G)) (label : (I → G) → V) (t : ℕ) (a : I → G) (root : a ∈ R)
    (thick : ∀ i x, x ∈ R → t ≤ (R.filter (fun y => ∀ j, j ≠ i → y j=x j)).card)
    (invariant : ∀ i x, x ∈ R → ∀ y ∈ R, (∀ j, j ≠ i → y j=x j) → label y=label x) :
    t^(Fintype.card I) ≤ (R.filter (fun y => label y=label a)).card := by
  classical
  have grow (T : Finset I) : ∃ B : Finset (I → G), B ⊆ R ∧ t^T.card ≤ B.card ∧
      ∀ u ∈ B, label u=label a ∧ ∀ j, j ∉ T → u j=a j := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨{a},singleton_subset_iff.mpr root,by simp,?_⟩
      intro u hu
      have eq := mem_singleton.mp hu
      subst u
      simp
    | @insert i T fresh ih =>
      obtain ⟨B,sub,large,agree⟩ := ih
      let line (u : I → G) := R.filter (fun y => ∀ j, j ≠ i → y j=u j)
      have independent : (B : Set (I → G)).PairwiseDisjoint line := by
        intro u hu v hv neq
        apply Finset.disjoint_left.mpr
        intro x xu xv
        apply neq
        funext j
        by_cases same : j=i
        · subst j
          exact ((agree u hu).2 i fresh).trans ((agree v hv).2 i fresh).symm
        · exact (((mem_filter.mp xu).2 j same).symm.trans ((mem_filter.mp xv).2 j same))
      refine ⟨B.biUnion line, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨u,_,hxu⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hxu).1
      · rw [card_insert_of_notMem fresh,pow_succ,card_biUnion independent]
        calc
          _ ≤ B.card*t := Nat.mul_le_mul_right _ large
          _ = ∑ _u ∈ B, t := by simp
          _ ≤ _ := sum_le_sum (fun u hu => thick i u (sub hu))
      · intro x hx
        obtain ⟨u,hu,xu⟩ := mem_biUnion.mp hx
        obtain ⟨xR,coords⟩ := mem_filter.mp xu
        refine ⟨(invariant i u (sub hu) x xR coords).trans (agree u hu).1, ?_⟩
        intro j hj
        have cuts : j ≠ i ∧ j ∉ T := by simpa only [mem_insert,not_or] using hj
        exact (coords j cuts.1).trans ((agree u hu).2 j cuts.2)
  obtain ⟨B,sub,large,agree⟩ := grow univ
  rw [card_univ] at large
  exact large.trans (card_le_card (fun x hx => mem_filter.mpr ⟨sub hx,(agree x hx).1⟩))

/-- Any original separately-invariant label on a dense arbitrary domain
has an actual large atom. There is one line label for each coordinate
and each choice of all the other coordinates. -/
theorem original_axis_invariant_atom {I G V : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    (S : Finset (I → G)) (label : (I → G) → V) (t : ℕ)
    (surplus : (Fintype.card I)*(Fintype.card G)^(Fintype.card I-1)*(t-1) < S.card)
    (invariant : ∀ i x, x ∈ S → ∀ y ∈ S, (∀ j, j ≠ i → y j=x j) → label y=label x) :
    ∃ a ∈ S, t^(Fintype.card I) ≤ (S.filter (fun y => label y=label a)).card := by
  classical
  let Line := (i : I) × ({j : I // j ≠ i} → G)
  let on (l : Line) (x : I → G) := ∀ j : {j : I // j ≠ l.1}, x j.val=l.2 j
  have rem (i : I) : Fintype.card {j : I // j ≠ i}=Fintype.card I-1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j : I => j=i)
  have lines : Fintype.card Line = (Fintype.card I)*(Fintype.card G)^(Fintype.card I-1) := by
    simp [Line,Fintype.card_sigma,Fintype.card_fun,rem]
  obtain ⟨R,nonempty,sub,core⟩ := nonempty_thick_original_core S (univ : Finset Line) on t
    (by simpa only [card_univ,lines] using surplus)
  obtain ⟨a,ha⟩ := nonempty
  have enough (i : I) (x : I → G) (hx : x ∈ R) :
      t ≤ (R.filter (fun y => ∀ j, j ≠ i → y j=x j)).card := by
    let l : Line := ⟨i,fun j => x j.val⟩
    have h := core l (mem_univ _) x hx (fun _ => rfl)
    have eq : R.filter (on l)=R.filter (fun y => ∀ j, j ≠ i → y j=x j) := by
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy,all⟩
        exact ⟨hy,fun j hj => all ⟨j,hj⟩⟩
      · rintro ⟨hy,all⟩
        exact ⟨hy,fun j => all j.val j.property⟩
    rwa [eq] at h
  have many := branch_thick_original_lines R label t a ha enough
    (fun i x hx y hy same => invariant i x (sub hx) y (sub hy) same)
  exact ⟨a,sub ha,many.trans (card_le_card (fun y hy =>
    mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩))⟩

end OMA.OriginalRectangleMass
