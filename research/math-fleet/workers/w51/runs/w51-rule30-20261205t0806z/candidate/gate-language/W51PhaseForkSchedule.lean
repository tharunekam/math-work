import W51PhaseForkIntervals

/-! If arbitrarily deep columns do not support two different forking
phases, the single forking phase follows a p-periodic permutation. -/

namespace W51.ForkSchedule
open W51.PhaseForkIntervals W51.GateLanguage

private def visits (f : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => visits f r n + if f n=r then 1 else 0

private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

private theorem total_zero (n : Nat) : total (fun _ => 0) n=0 := by
  induction n with | zero => rfl | succ n ih => simpa [total] using ih

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun j => f j+g j) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem one (r n : Nat) :
    total (fun j => if r=j then 1 else 0) n=if r<n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases earlier : r<n
    · rw [if_pos earlier,if_neg (by omega : ¬r=n),if_pos (by omega : r<n+1)]
    · by_cases e : r=n
      · subst r; simp
      · rw [if_neg earlier,if_neg e,if_neg (by omega : ¬r<n+1)]

private theorem budget (f : Nat → Nat) (p n : Nat) (bounded : ∀ j, j<n → f j<p) :
    total (fun r => visits f r n) p=n := by
  induction n with
  | zero => exact total_zero p
  | succ n ih =>
    change total (fun r => visits f r n+(if f n=r then 1 else 0)) p=n+1
    rw [total_add,ih (fun j hj => bounded j (by omega)),one,if_pos (bounded n (by omega))]

private theorem mono (f : Nat → Nat) (r a b : Nat) (le : a≤b) : visits f r a≤visits f r b := by
  induction b with
  | zero =>
    have equal : a=0 := by omega
    simpa only [equal] using (Nat.le_refl (visits f r 0))
  | succ b ih =>
    by_cases small : a≤b
    · have before := ih small
      rw [visits]; omega
    · have equal : a=b+1 := by omega
      simpa only [equal] using (Nat.le_refl (visits f r (b+1)))

private theorem hit (f : Nat → Nat) (r j : Nat) (e : f j=r) : 1≤visits f r (j+1) := by
  rw [visits,if_pos e]; omega

private theorem twice (f : Nat → Nat) (r a b n : Nat) (ab : a<b) (hi : b<n)
    (ea : f a=r) (eb : f b=r) : 2≤visits f r n := by
  have atA := hit f r a ea
  have before := mono f r (a+1) b (by omega)
  have atB : 2≤visits f r (b+1) := by rw [visits,if_pos eb]; omega
  exact Nat.le_trans atB (mono f r (b+1) n (by omega))

private theorem lower (f : Nat → Nat) (n : Nat) (h : ∀ j, j<n → 1≤f j) : n≤total f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have before := ih (fun j hj => h j (by omega))
    have now := h n (by omega)
    rw [total]; omega

private theorem excess (f : Nat → Nat) (n r : Nat) (h : ∀ j, j<n → 1≤f j)
    (valid : r<n) (large : 2≤f r) : n+1≤total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : r=n
    · subst r
      have old := lower f n (fun j hj => h j (by omega))
      omega
    · have old := ih (fun j hj => h j (by omega)) (by omega)
      have now := h n (by omega)
      omega

private theorem no_duplicate (p : Nat) (f : Nat → Nat) (bound : ∀ j, j<p → f j<p)
    (onto : ∀ r, r<p → ∃ j, j<p ∧ f j=r) (a b : Nat) (ha : a<p) (hb : b<p) (e : f a=f b) : a=b := by
  have all (r : Nat) (hr : r<p) : 1≤visits f r p := by
    obtain ⟨j,h,x⟩ := onto r hr
    exact Nat.le_trans (hit f r j x) (mono f r (j+1) p (by omega))
  by_cases equal : a=b
  · exact equal
  · have two : 2≤visits f (f a) p := by
      by_cases first : a<b
      · exact twice f (f a) a b p first hb rfl e.symm
      · exact twice f (f a) b a p (by omega) ha e.symm rfl
    have large := excess (fun r => visits f r p) p (f a) all (bound a ha) two
    rw [budget f p p bound] at large
    omega

/-- A covering of every p-column interval by all p phases becomes
a periodic permutation as soon as each column carries at most one phase. -/
theorem unique_schedule (F : Nat → Nat → Prop) (p N : Nat) (hp : 0<p)
    (cover : ∀ r, r<p → ∀ d, N≤d → ∃ n, d≤n ∧ n<d+p ∧ F r n)
    (unique : ∀ n, N≤n → ∀ r q, r<p → q<p → F r n → F q n → r=q) :
    ∃ label : Nat → Nat, (∀ n, label n<p) ∧
      (∀ n, N≤n → label (n+p)=label n) ∧
      (∀ n, N≤n → ∀ r, r<p → (F r n ↔ label n=r)) ∧
      (∀ d, N≤d → ∀ a b, a<p → b<p → label (d+a)=label (d+b) → a=b) := by
  classical
  let eligible (n : Nat) := ∃ r, r<p ∧ F r n
  let label (n : Nat) := if h : eligible n then Classical.choose h else 0
  have small (n : Nat) : label n<p := by
    by_cases h : eligible n
    · simpa only [label,dif_pos h] using (Classical.choose_spec h).1
    · simpa only [label,dif_neg h] using hp
  have label_matches (n : Nat) (late : N≤n) (r : Nat) (hr : r<p) (e : F r n) : label n=r := by
    have available : eligible n := ⟨r,hr,e⟩
    rw [show label n=Classical.choose available by simp [label,available]]
    exact unique n late _ r (Classical.choose_spec available).1 hr (Classical.choose_spec available).2 e
  have onto (d : Nat) (late : N≤d) (r : Nat) (hr : r<p) :
      ∃ j, j<p ∧ label (d+j)=r ∧ F r (d+j) := by
    obtain ⟨n,l,h,e⟩ := cover r hr d late
    have ix : d+(n-d)=n := by omega
    exact ⟨n-d,by omega,by simpa only [ix] using label_matches n (by omega) r hr e,by simpa only [ix] using e⟩
  have distinct (d : Nat) (late : N≤d) (a b : Nat) (ha : a<p) (hb : b<p)
      (e : label (d+a)=label (d+b)) : a=b := by
    apply no_duplicate p (fun j => label (d+j)) (fun j _ => small (d+j)) _ a b ha hb e
    intro r hr
    obtain ⟨j,h,x,_⟩ := onto d late r hr
    exact ⟨j,h,x⟩
  have occupied (n : Nat) (late : N≤n) : F (label n) n := by
    obtain ⟨j,h,at_,exists_⟩ := onto n late (label n) (small n)
    have e : j=0 := distinct n late j 0 h hp (by simpa using at_)
    simpa only [e,Nat.add_zero] using exists_
  refine ⟨label,small,?_,?_,distinct⟩
  · intro n late
    obtain ⟨j,h,at_,_⟩ := onto (n+1) (by omega) (label n) (small n)
    by_cases inside : j+1<p
    · have e : j+1=0 := distinct n late (j+1) 0 inside hp (by simpa only [Nat.add_zero,show n+(j+1)=n+1+j by omega] using at_)
      omega
    · simpa only [show n+1+j=n+p by omega] using at_
  · intro n late r hr
    constructor
    · exact label_matches n late r hr
    · intro e; exact e ▸ occupied n late

/-- Under a center clock, either two different phases fork together at
arbitrarily deep single-cell extensions, or the unique forking phases
eventually cycle through a permutation of all p residues. -/
theorem physical_dichotomy (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) :
    (∀ T, ∃ n r q, T≤n ∧ r<p ∧ q<p ∧ r≠q ∧ Branch s N p r n ∧ Branch s N p q n) ∨
    ∃ D, ∃ lab : Nat → Nat, (∀ n, lab n<p) ∧ (∀ n, D≤n → lab (n+p)=lab n) ∧
      (∀ n, D≤n → ∀ r, r<p → (Branch s N p r n ↔ lab n=r)) ∧
      ∀ d, D≤d → ∀ a b, a<p → b<p → lab (d+a)=lab (d+b) → a=b := by
  classical
  by_cases many : ∀ T, ∃ n r q, T≤n ∧ r<p ∧ q<p ∧ r≠q ∧ Branch s N p r n ∧ Branch s N p q n
  · exact Or.inl many
  · right
    obtain ⟨D,bound⟩ := Classical.not_forall.mp many
    refine ⟨D,?_⟩
    apply unique_schedule (Branch s N p) p D hp
    · intro r hr d _
      exact every_interval s start update N p hp center r d hr
    · intro n late r q hr hq fr fq
      exact Classical.byContradiction (fun diff => bound ⟨n,r,q,late,hr,hq,diff,fr,fq⟩)

#print axioms unique_schedule
#print axioms physical_dichotomy
end W51.ForkSchedule
