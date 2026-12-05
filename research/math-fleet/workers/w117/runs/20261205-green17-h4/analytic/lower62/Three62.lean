import IntervalCounts

/-! In 62 cells the only three-point transversals of all length-17 progressions have spacing 17. -/
namespace Green17Three62
open Green17Prefix204 Green17Prefix138

def Hit (f : Nat → Bool) (n : Nat) : Prop := ∀ a d : Nat, 0<d → a+16*d<n →
  ∃ j : Nat, j<17 ∧ f (a+j*d)=true

def Free (f : Nat → Bool) (n : Nat) : Prop := ∀ a d : Nat, 0<d → a+2*d<n →
  f a=true → f (a+d)=true → f (a+2*d)=true → False

def rows : List (Nat × Nat) := [(45,1),(28,1),(11,1),(0,3),(1,3),(2,3),(13,2),(14,2),(15,1),(30,1),(18,2),(1,2),(17,2),(0,2)]

def misses (q : Nat × Nat) (i : Nat) : Bool :=
  decide (i<q.1 ∨ q.1+16*q.2<i ∨ i%q.2≠q.1%q.2)

def fixed (a b c : Nat) : Prop := 11≤a ∧ b=a+17 ∧ c=a+34

instance (a b c : Nat) : Decidable (fixed a b c) := by unfold fixed; infer_instance

def lookup (a b c : Nat) : Bool :=
  if fixed a b c then true else rows.any (fun q => misses q a && misses q b && misses q c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : (List.range 17).all (fun a => (List.range 17).all (fun b =>
    (List.range 17).all (fun c => lookup a (17+b) (34+c))))=true := by decide +kernel

theorem valid : rows.all (fun q => decide (0<q.2 ∧ q.1+16*q.2<62))=true := by decide +kernel

theorem ne_of_misses (s d i j : Nat) (lt : j<17) (miss : misses (s,d) i=true) :
    s+j*d≠i := by
  intro eqn
  subst i
  have le := Nat.mul_le_mul_right d (show j≤16 by omega)
  have md := Nat.add_mul_mod_self_right s j d
  simp only [misses,decide_eq_true_eq] at miss
  omega

theorem four_points (f : Nat → Bool) (a b c u : Nat) (ab : a<b) (bc : b<c)
    (bound : c<62) (hu : u<62) (ua : u≠a) (ub : u≠b) (uc : u≠c)
    (ar : f a=true) (br : f b=true) (cr : f c=true) (ur : f u=true) :
    4≤count f 0 62 := by
  have nd : [a,b,c,u].Nodup := by
    simp [List.nodup_cons]
    repeat' apply And.intro
    all_goals omega
  have out := count_of_original_points f 0 62 [a,b,c,u] nd (by
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h <;> subst i <;> refine ⟨by omega,by omega,?_⟩ <;> assumption)
  exact out

def Triple (f : Nat → Bool) : Prop :=
  ∃ a : Nat, 11≤a ∧ a<17 ∧ f a=true ∧ f (a+17)=true ∧ f (a+34)=true

theorem alternative (f : Nat → Bool) (hit : Hit f 62) : Triple f ∨ 4≤count f 0 62 := by
  obtain ⟨a,ha,ar⟩ := hit 0 1 (by decide) (by decide)
  obtain ⟨b,hb,br⟩ := hit 17 1 (by decide) (by decide)
  obtain ⟨c,hc,cr⟩ := hit 34 1 (by decide) (by decide)
  simp only [Nat.mul_one,Nat.zero_add] at ar
  simp only [Nat.mul_one] at br cr
  by_cases aligned : fixed a (17+b) (34+c)
  · obtain ⟨lo,bfix,cfix⟩ := aligned
    exact Or.inl ⟨a,lo,ha,ar,bfix ▸ br,cfix ▸ cr⟩
  have h₁ := List.all_eq_true.mp table a (List.mem_range.mpr ha)
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr hb)
  have h₃ := List.all_eq_true.mp h₂ c (List.mem_range.mpr hc)
  change lookup a (17+b) (34+c)=true at h₃
  simp only [lookup,if_neg aligned] at h₃
  obtain ⟨⟨s,d⟩,row,clear⟩ := List.any_eq_true.mp h₃
  have legal := of_decide_eq_true (List.all_eq_true.mp valid (s,d) row)
  change 0<d ∧ s+16*d<62 at legal
  simp only [Bool.and_eq_true] at clear
  obtain ⟨⟨ma,mb⟩,mc⟩ := clear
  obtain ⟨j,hj,red⟩ := hit s d legal.1 legal.2
  have le := Nat.mul_le_mul_right d (show j≤16 by omega)
  exact Or.inr (four_points f a (17+b) (34+c) (s+j*d) (by omega) (by omega) (by omega)
    (by omega) (ne_of_misses s d a j hj ma) (ne_of_misses s d _ j hj mb)
    (ne_of_misses s d _ j hj mc) ar br cr red)

theorem shape (f : Nat → Bool) (hit : Hit f 62) (cap : count f 0 62≤3) :
    ∃ a : Nat, 11≤a ∧ a<17 ∧ ∀ i : Nat, i<62 → (f i=true ↔ i=a ∨ i=a+17 ∨ i=a+34) := by
  rcases alternative f hit with aligned|full
  · obtain ⟨a,lo,hi,r0,r1,r2⟩ := aligned
    refine ⟨a,lo,hi,?_⟩
    intro i lim
    constructor
    · intro red
      by_cases p : i=a
      · exact Or.inl p
      by_cases q : i=a+17
      · exact Or.inr (Or.inl q)
      by_cases r : i=a+34
      · exact Or.inr (Or.inr r)
      have h := four_points f a (a+17) (a+34) i (by omega) (by omega) (by omega)
        lim p q r r0 r1 r2 red
      omega
    · intro eqn
      rcases eqn with e|e|e <;> subst i <;> assumption
  · omega

theorem four (f : Nat → Bool) (free : Free f 62) (hit : Hit f 62) : 4≤count f 0 62 := by
  rcases alternative f hit with aligned|full
  · obtain ⟨a,_,hi,r0,r1,r2⟩ := aligned
    exact False.elim (free a 17 (by decide) (by omega) r0 r1 r2)
  · exact full

theorem interval (f : Nat → Bool) (n s : Nat) (free : Free f n) (hit : Hit f n) (fit : s+62≤n) :
    4≤count f s 62 := by
  let g := fun i => f (s+i)
  have rg : Free g 62 := by
    intro a d dp lim h0 h1 h2
    exact free (s+a) d dp (by omega) h0 (by simpa only [g,Nat.add_assoc] using h1)
      (by simpa only [g,Nat.add_assoc] using h2)
  have bg : Hit g 62 := by
    intro a d dp lim
    obtain ⟨j,hj,found⟩ := hit (s+a) d dp (by omega)
    exact ⟨j,hj,by simpa only [g,Nat.add_assoc] using found⟩
  have h := four g rg bg
  simpa only [g,translated,Nat.add_zero] using h

#print axioms shape
#print axioms four
#print axioms interval
end Green17Three62
