prelude
import RamseyTwinForest

namespace Erdos77AdaptiveTwins

private theorem zero_from_off (t : Tree) (s : Vertex t→Bool) (off : ∀v,s v=false) : count t s=0 := by
  have eq:s=(fun _ => false):=funext off
  rw [eq,count_zero]

/-- The witnesses from budget_attained attain the maximum: no clique of
the corresponding color can use both sides of an opposite-colored join. -/
theorem budget_upper (t : Tree) (c : Bool) : TreeCap t c (budget c t) := by
  induction t with
  | leaf =>
    intro s _
    change (if s () then 1 else 0)≤1
    cases s (); decide;decide
  | node d a b ih jh =>
    intro s cl
    let L:=fun x : Vertex a => s (.inl x)
    let R:=fun y : Vertex b => s (.inr y)
    have l:Clique (edge a) c L:=by
      intro x y ne sx sy
      exact cl (.inl x) (.inl y) (fun h => ne (Sum.inl.inj h)) sx sy
    have r:Clique (edge b) c R:=by
      intro x y ne sx sy
      exact cl (.inr x) (.inr y) (fun h => ne (Sum.inr.inj h)) sx sy
    have hl:=ih L l
    have hr:=jh R r
    change count a L+count b R≤_
    by_cases same:d=c
    · rw [budget,if_pos same]
      exact Nat.add_le_add hl hr
    · rw [budget,if_neg same]
      by_cases live:∃x,L x=true
      · obtain ⟨x,sx⟩:=live
        have off (y : Vertex b) : R y=false:=by
          cases eq:R y with
          | false => rfl
          | true =>
            have bad:d=c:=cl (.inl x) (.inr y) (by intro h;cases h) sx eq
            exact (same bad).elim
        rw [zero_from_off b R off,Nat.add_zero]
        exact Nat.le_trans hl (Nat.le_max_left _ _)
      · have off (x : Vertex a) : L x=false:=by
          cases eq:L x with
          | false => rfl
          | true => exact (live ⟨x,eq⟩).elim
        rw [zero_from_off a L off,Nat.zero_add]
        exact Nat.le_trans hr (Nat.le_max_right _ _)

private theorem sum_congrN (n : Nat) (f g : Nat→Nat) (eq : ∀i,i<n → f i=g i) : sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN,sumN,ih (fun i hi => eq i (by omega)),eq n (by omega)]

/-- Every monochromatic original clique constrains the sum of the exact
fiber budgets over it. The same statement holds for both colors. -/
theorem weighted_clique_budget (n : Nat) (T : Nat→Tree) (G : Nat→Nat→Bool) (c : Bool) (k : Nat)
    (cap : GlobalCap n T G c k) (A : Nat→Bool) (am : Clique G c A) :
    sumN n (fun i => if A i then budget c (T i) else 0)≤k := by
  classical
  let S (i : Nat) : Vertex (T i)→Bool := Classical.choose (budget_attained (T i) c)
  have sm (i : Nat) : Clique (edge (T i)) c (S i) := (Classical.choose_spec (budget_attained (T i) c)).1
  have sz (i : Nat) : count (T i) (S i)=budget c (T i) := (Classical.choose_spec (budget_attained (T i) c)).2
  let pick : Point T→Bool:=fun x => A x.1 && S x.1 x.2
  have both (i : Nat) (u : Vertex (T i)) (h : pick ⟨i,u⟩=true) : A i=true ∧ S i u=true := by
    cases hi:A i <;> cases hs:S i u <;> simp_all [pick]
  have clique:Clique (network T G) c pick := by
    intro x y ne sx sy
    obtain ⟨i,u⟩:=x
    obtain ⟨j,v⟩:=y
    obtain ⟨ai,iu⟩:=both i u sx
    obtain ⟨aj,jv⟩:=both j v sy
    by_cases same:i=j
    · subst j
      have diff:u≠v:=fun h => ne (congrArg (fun w : Vertex (T i) => (⟨i,w⟩ : Point T)) h)
      simpa [network] using sm i u v diff iu jv
    · simpa [network,same] using am i j same ai aj
  have available:=cap pick clique
  have eq:measure n T pick=sumN n (fun i => if A i then budget c (T i) else 0) := by
    apply sum_congrN
    intro i _
    cases h:A i with
    | false =>
      have F : (fun u : Vertex (T i) => pick ⟨i,u⟩)=(fun _ => false):=by funext u;simp [pick,h]
      rw [F,count_zero]
      rfl
    | true =>
      have F : (fun u : Vertex (T i) => pick ⟨i,u⟩)=S i:=by funext u;simp [pick,h]
      rw [F,sz]
      rfl
  rw [eq] at available
  exact available

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.budget_upper
#print axioms Erdos77AdaptiveTwins.weighted_clique_budget
