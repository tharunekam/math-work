import W51PhasePhysical

namespace W51.PhaseWindow

open W51.RecurringFork W51.GateLanguage

/-- A word seen arbitrarily late in a sequence of finite observations. -/
def Seen (x : Nat → Nat) (v : Nat) : Prop := ∀ T, ∃ t, T≤t ∧ x t=v

private theorem lift_seen {x y : Nat → Nat} (m : Nat) (bound : ∀ t, y t<m) {v : Nat} (seen : Seen x v) :
    ∃ a, ∀ T, ∃ t, T≤t ∧ x t=v ∧ y t=a := by
  let P (T a : Nat) := ∃ t, T≤t ∧ x t=v ∧ y t=a
  have down (t u a : Nat) (h : t≤u) : P u a → P t a := by
    rintro ⟨j,late,f,g⟩; exact ⟨j,by omega,f,g⟩
  have obtainAt (T : Nat) : ∃ a, a<m ∧ P T a := by
    obtain ⟨t,h,e⟩ := seen T
    exact ⟨y t,bound t,t,h,e,rfl⟩
  obtain ⟨a,_,h⟩ := finite_choice m P down obtainAt
  exact ⟨a,h⟩

private theorem grow (n m : Nat) (x y : Nat → Nat) (bound : ∀ t, y t<m)
    (project : ∀ t u, y t=y u → x t=x u)
    (v a b : Nat) (ab : a≠b)
    (split_ : ∀ T, ∃ t u, T≤t ∧ T≤u ∧ x t=v ∧ x u=v ∧ y t=a ∧ y u=b)
    (labels : Fin n → Nat) (unique : ∀ i j, labels i=labels j → i=j)
    (seen : ∀ i, Seen x (labels i)) :
    ∃ extended : Fin (n+1) → Nat,
      (∀ i j, extended i=extended j → i=j) ∧ ∀ i, Seen y (extended i) := by
  classical
  have lift (i : Fin n) := lift_seen m bound (seen i)
  let f (i : Fin n) := Classical.choose (lift i)
  have observes (i : Fin n) := Classical.choose_spec (lift i)
  have witness (i : Fin n) : ∃ t, x t=labels i ∧ y t=f i := by
    obtain ⟨t,_,e,h⟩ := observes i 0
    exact ⟨t,e,h⟩
  have distinct (i j : Fin n) (eq : f i=f j) : i=j := by
    obtain ⟨t,l₁,e₁⟩ := witness i
    obtain ⟨u,l₂,e₂⟩ := witness j
    exact unique i j (l₁.symm.trans ((project t u (e₁.trans (eq.trans e₂.symm))).trans l₂))
  obtain ⟨t,u,_,_,lt,lu,at_,au⟩ := split_ 0
  have owner (z : Nat) (origin : Nat) (l : x origin=v) (e : y origin=z)
      (i : Fin n) (h : f i=z) : labels i=v := by
    obtain ⟨j,k,q⟩ := witness i
    exact k.symm.trans ((project j origin (q.trans (h.trans e.symm))).trans l)
  have fresh : (∀ i, f i≠a) ∨ (∀ i, f i≠b) := by
    by_cases found : ∃ i, f i=a
    · right
      obtain ⟨i,ia⟩ := found
      intro j jb
      have ij := unique i j ((owner a t lt at_ i ia).trans (owner b u lu au j jb).symm)
      subst j
      exact ab (ia.symm.trans jb)
    · exact Or.inl (fun i h => found ⟨i,h⟩)
  have supply : ∃ z, (∀ i, f i≠z) ∧ Seen y z := by
    rcases fresh with fa|fb
    · refine ⟨a,fa,fun T => ?_⟩
      obtain ⟨j,_,hj,_,_,_,e,_⟩ := split_ T
      exact ⟨j,hj,e⟩
    · refine ⟨b,fb,fun T => ?_⟩
      obtain ⟨_,j,_,hj,_,_,_,e⟩ := split_ T
      exact ⟨j,hj,e⟩
  obtain ⟨z,unused,recurs⟩ := supply
  let both (i : Fin (n+1)) : Nat := if h : i.val<n then f ⟨i.val,h⟩ else z
  refine ⟨both,?_,?_⟩
  · intro i j eq
    by_cases h : i.val<n <;> by_cases k : j.val<n
    · have e : f ⟨i.val,h⟩=f ⟨j.val,k⟩ := by simpa only [both,dif_pos h,dif_pos k] using eq
      exact Fin.ext (congrArg (fun u : Fin n => u.val) (distinct _ _ e))
    · exact False.elim (unused ⟨i.val,h⟩ (by simpa only [both,dif_pos h,dif_neg k] using eq))
    · exact False.elim (unused ⟨j.val,k⟩ (by simpa only [both,dif_neg h,dif_pos k] using eq.symm))
    · apply Fin.ext
      have := i.isLt; have := j.isLt
      omega
  · intro i
    by_cases h : i.val<n
    · intro T
      obtain ⟨j,hj,_,e⟩ := observes ⟨i.val,h⟩ T
      exact ⟨j,hj,by simpa only [both,dif_pos h] using e⟩
    · simpa only [both,dif_neg h] using recurs

/-- Every clock phase has at least k+1 different recurrent spatial words
of width k*p. Each word occurs at actual times of that same phase. -/
theorem phase_diversity (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p : Nat) (hp : 0<p)
    (clock : Repeats (fun t => s t 0) N p) (r : Nat) (hr : r<p) (k : Nat) :
    ∃ f : Fin (k+1) → Nat, (∀ i j, f i=f j → i=j) ∧
      ∀ i, Seen (fun t => window s (N+(r+p*t)) (p*k)) (f i) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),fun _ T => ?_⟩
    exact ⟨T,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨f,unique,seen⟩ := ih
    obtain ⟨v,a,b,_,_,_,diff,split_⟩ := each_phase s start update N p hp clock r (p*k) hr
    let row (d t : Nat) := window s (N+(r+p*t)) d
    have proj (t u : Nat) (eq : row (p*k+p) t=row (p*k+p) u) : row (p*k) t=row (p*k) u := by
      apply (pack_ext _ _ _).mpr
      intro i hi
      exact (pack_ext _ _ _).mp eq i (by omega)
    have h := grow (k+1) (2^(p*k+p)) (row (p*k)) (row (p*k+p)) (fun _ => pack_bound _ _)
      proj v a b diff split_ f unique seen
    simpa only [row,Nat.mul_succ] using h

#print axioms Seen
#print axioms phase_diversity
end W51.PhaseWindow
