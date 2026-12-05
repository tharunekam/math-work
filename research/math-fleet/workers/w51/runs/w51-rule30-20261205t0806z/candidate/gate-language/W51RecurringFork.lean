import W51StrobedStrip

namespace W51.RecurringFork

open W51.FiniteGateGraph W51.StrobedStrip W51.GateLanguage

/-- A finite graph recording an actual aperiodic labelled path has two
actual visits to the same state with different successor states. -/
theorem fork (n : Nat) (x : Nat → Nat) (label : Nat → Bool)
    (bound : ∀ t, x t<n)
    (ap : ∀ T p, 0<p → ∃ t, T≤t ∧ label (x (t+p))≠label (x t)) :
    ∃ t u, x t=x u ∧ x (t+1)≠x (u+1) := by
  apply Classical.byContradiction
  intro no
  let E := observed x
  have path (t : Nat) : E (x t) (x (t+1)) := ⟨t,rfl,rfl⟩
  have determ (a b c : Nat) (ab : E a b) (ac : E a c) : b=c := by
    obtain ⟨t,eq₁,b₁⟩ := ab
    obtain ⟨u,eq₂,b₂⟩ := ac
    apply Classical.byContradiction
    intro ne
    exact no ⟨t,u,eq₁.trans eq₂.symm,fun h => ne (b₁.symm.trans (h.trans b₂))⟩
  obtain ⟨v,L,k,short,f,g,different⟩ := two_loops n E label x bound path ap
  have same (i : Nat) (hi : i≤L) : f.vertex i=g.vertex i := by
    induction i with
    | zero => exact f.first.trans g.first.symm
    | succ i ih =>
      have h := g.step i (by omega)
      rw [← ih (by omega)] at h
      exact determ _ _ _ (f.step i (by omega)) h
  exact different (congrArg label (same k (by omega)))

theorem finite_choice (n : Nat) (P : Nat → Nat → Prop)
    (down : ∀ t u j, t≤u → P u j → P t j)
    (some : ∀ t, ∃ j, j<n ∧ P t j) : ∃ j, j<n ∧ ∀ t, P t j := by
  induction n with
  | zero => obtain ⟨_,h,_⟩ := some 0; omega
  | succ n ih =>
    by_cases top : ∀ t, P t n
    · exact ⟨n,by omega,top⟩
    · obtain ⟨T,miss⟩ := Classical.not_forall.mp top
      apply Exists.elim (ih ?_)
      · rintro j ⟨small,h⟩
        exact ⟨j,by omega,h⟩
      · intro t
        obtain ⟨j,small,h⟩ := some (max T t)
        have ne : j≠n := by
          intro eq
          exact miss (eq ▸ down T (max T t) j (Nat.le_max_left _ _) h)
        exact ⟨j,by omega,down t (max T t) j (Nat.le_max_right _ _) h⟩

theorem pack_ext (n : Nat) (a b : Nat → Bool) :
    pack a n=pack b n ↔ ∀ i, i<n → a i=b i := by
  induction n generalizing a b with
  | zero => exact ⟨fun _ i hi => False.elim (by omega),fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro eq
      have first : a 0=b 0 := by
        have e := congrArg (fun z : Nat => z%2) eq
        change pack a (n+1)%2=pack b (n+1)%2 at e
        rw [pack,pack,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at e
        cases l : a 0 <;> cases r : b 0 <;> simp_all
      have tail : pack (fun i => a (i+1)) n=pack (fun i => b (i+1)) n := by
        rw [pack,pack,first] at eq
        omega
      intro i hi
      cases i with
      | zero => exact first
      | succ i => exact (ih _ _).mp tail i (by omega)
    · intro all
      have tail := (ih (fun i => a (i+1)) (fun i => b (i+1))).mpr
        (fun i hi => all (i+1) (by omega))
      rw [pack,pack,all 0 (by omega),tail]

theorem pack_bound (n : Nat) (x : Nat → Bool) : pack x n<2^n := by
  induction n generalizing x with
  | zero => change 0<1; decide
  | succ n ih =>
    have h := ih (fun i => x (i+1))
    rw [pack,Nat.pow_succ]
    cases x 0 <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

/-- For each positive history length, one word has arbitrarily late actual
occurrences followed by either Boolean value. -/
theorem recurrent_extensions (b : Nat → Bool) (non : ¬ EventuallyPeriodic b) (d : Nat) :
    ∃ w, w<2^(d+1) ∧ ∀ T (z : Bool), ∃ j, T≤j ∧
      pack (fun i => b (j+i)) (d+1)=w ∧ b (j+(d+1))=z := by
  let code (t : Nat) := pack (fun i => b (t+i)) (d+1)
  let P (T w : Nat) := ∀ z : Bool, ∃ j, T≤j ∧ code j=w ∧ b (j+(d+1))=z
  have down (t u j : Nat) (le : t≤u) (h : P u j) : P t j := by
    intro z
    obtain ⟨v,hv,r,y⟩ := h z
    exact ⟨v,by omega,r,y⟩
  apply finite_choice (2^(d+1)) P down
  intro T
  let x (t : Nat) := code (T+t)
  let head (z : Nat) := z%2==1
  have first (i : Nat) : head (x i)=b (T+i) := by
    unfold head x code
    rw [pack,Nat.add_mul_mod_self_left,Nat.add_zero]
    cases b (T+i) <;> rfl
  have ap (A p : Nat) (hp : 0<p) : ∃ t, A≤t ∧ head (x (t+p))≠head (x t) := by
    apply Classical.byContradiction
    intro miss
    apply non
    refine ⟨T+A,p,hp,?_⟩
    intro t ht
    have lo : T+(t-T)=t := by omega
    have hi : T+(t-T+p)=t+p := by omega
    calc
      _ = head (x (t-T+p)) := by rw [first,hi]
      _ = head (x (t-T)) := Classical.byContradiction (fun bad => miss ⟨t-T,by omega,bad⟩)
      _ = _ := by rw [first,lo]
  obtain ⟨t,u,current,next⟩ := fork _ x head (fun i => pack_bound _ _) ap
  have prefixEq := (pack_ext (d+1) (fun i => b ((T+t)+i)) (fun i => b ((T+u)+i))).mp current
  have forked : b (T+t+(d+1))≠b (T+u+(d+1)) := by
    intro eq
    apply next
    apply (pack_ext _ _ _).mpr
    intro i hi
    by_cases h : i<d
    · simpa only [show T+(t+1)+i=T+t+(i+1) by omega,
        show T+(u+1)+i=T+u+(i+1) by omega] using prefixEq (i+1) (by omega)
    · have j : i=d := by omega
      simpa only [j,show T+(t+1)+d=T+t+(d+1) by omega,
        show T+(u+1)+d=T+u+(d+1) by omega] using eq
  refine ⟨x t,pack_bound _ _,?_⟩
  intro z
  by_cases e : b (T+t+(d+1))=z
  · exact ⟨T+t,by omega,rfl,e⟩
  · have v : b (T+u+(d+1))=z := by
      cases f : b (T+t+(d+1)) <;> cases g : b (T+u+(d+1)) <;> cases z <;> simp_all
    exact ⟨T+u,by omega,current.symm,v⟩

#print axioms fork
#print axioms finite_choice
#print axioms pack_ext
#print axioms pack_bound
#print axioms recurrent_extensions
end W51.RecurringFork
