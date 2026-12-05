import W96PairDeletion
import W96QuarterArcs

/-! Both finite extension steps in the quarter-arc perfect-difference construction. -/

namespace W96QuarterExtension

open W96ProtectedGap W96SumDeletion W96PairDeletion W96QuarterArcs

/-- The enlarged finite part; allowing equal marks includes one-mark insertion. -/
def enlarged (F : Finset ℕ) (m n : ℕ) : Set ℕ :=
  (F : Set ℕ) ∪ {x | x = m ∨ x = n}

private theorem restrict_sidon {A B : Set ℕ} (h : IsSidon B) (sub : A ⊆ B) : IsSidon A :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

private theorem two_sidon (m n : ℕ) : IsSidon {x : ℕ | x = m ∨ x = n} := by
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) d (rfl | rfl) he <;> omega

private theorem gap_label {F : Finset ℕ} {m n a b : ℕ} (hmn : m ≤ n)
    (above : ∀ f ∈ F, f < m) (ha : a ∈ enlarged F m n) (hb : b ∈ enlarged F m n)
    (hab : a < b) : (a ∈ F ∧ b ∈ F) ∨ b-a ∈ pairGaps F m n := by
  rcases ha with ha | ha
  · rcases hb with hb | (rfl | rfl)
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
  · rcases hb with hb | hb
    · have h := above b hb
      rcases ha with rfl | rfl <;> omega
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      all_goals first | omega | exact Or.inr (Finset.mem_insert_self _ _)

private theorem sum_label {F : Finset ℕ} {m n a b : ℕ}
    (ha : a ∈ enlarged F m n) (hb : b ∈ enlarged F m n) :
    (a ∈ F ∧ b ∈ F) ∨ a+b ∈ pairSums F m n := by
  have mix {f z : ℕ} (hf : f ∈ F) (hz : z = m ∨ z = n) : z+f ∈ pairSums F m n := by
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,hf,rfl⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,hf,rfl⟩)))
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (by simpa only [Nat.add_comm a b] using mix ha hb)
  · rcases hb with hb | hb
    · exact Or.inr (mix hb ha)
    · right
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · have h : 2*m ∈ newSums F m := Finset.mem_insert_self _ _
        simpa only [pairSums, two_mul] using
          (Finset.mem_insert_of_mem (Finset.mem_union_left (newSums F n) h) :
            2*m ∈ pairSums F m n)
      · exact Finset.mem_insert_self _ _
      · rw [Nat.add_comm]
        exact Finset.mem_insert_self _ _
      · have h : 2*n ∈ newSums F n := Finset.mem_insert_self _ _
        simpa only [pairSums, two_mul] using
          (Finset.mem_insert_of_mem (Finset.mem_union_right (newSums F m) h) :
            2*n ∈ pairSums F m n)

private theorem glue {F : Finset ℕ} {T : Set ℕ} {α : ℝ} {B m n : ℕ} (R : Finset ℕ)
    (old : IsSidon ((F : Set ℕ) ∪ T))
    (phaseF : ∀ f ∈ F, nearParity α 0 f) (phaseT : ∀ x ∈ T, nearParity α 1 x)
    (phaseM : nearParity α 0 m) (phaseN : nearParity α 0 n)
    (bound : ∀ f ∈ F, f ≤ B) (hmn : m ≤ n) (far : 2*B < m) (width : B+(n-m) < m)
    (noOldGap : ∀ a ∈ F, ∀ b ∈ F, a < b → b-a ≠ n-m)
    (gaps : ∀ x ∈ T, ∀ y ∈ T \ (R : Set ℕ), x < y → y-x ∉ pairGaps F m n)
    (sums : ∀ x ∈ T \ (R : Set ℕ), ∀ y ∈ T \ (R : Set ℕ), x+y ∉ pairSums F m n) :
    IsSidon (enlarged F m n ∪ (T \ (R : Set ℕ))) := by
  have hF : IsSidon (F : Set ℕ) := restrict_sidon old (fun _ hz => Or.inl hz)
  have hT : IsSidon T := restrict_sidon old (fun _ hz => Or.inr hz)
  have prior := (W96QuarterArcs.sidon_union_iff hF hT phaseF phaseT).mp old
  have window (x : ℕ) (hx : x ∈ {z : ℕ | z = m ∨ z = n}) : m ≤ x ∧ x ≤ m+(n-m) := by
    rcases hx with rfl | rfl <;> omega
  have hE : IsSidon (enlarged F m n) := by
    apply W96SidonExtension.sidon_union_window (S := B) (U := m) (W := n-m) hF
      (two_sidon m n) bound window far width
    intro a ha b hb x hx y hy hab hxy he
    have neq := noOldGap a ha b hb hab
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have phaseE (z : ℕ) (hz : z ∈ enlarged F m n) : nearParity α 0 z := by
    rcases hz with hf | (rfl | rfl)
    · exact phaseF z hf
    · exact phaseM
    · exact phaseN
  have kept : IsSidon (T \ (R : Set ℕ)) := restrict_sidon hT (fun _ hz => hz.1)
  apply (W96QuarterArcs.sidon_union_iff hE kept phaseE (fun z hz => phaseT z hz.1)).mpr
  constructor
  · intro a ha b hb x hx y hy hab hxy eqn
    have above (f : ℕ) (hf : f ∈ F) : f < m := by have h := bound f hf; omega
    rcases gap_label hmn above ha hb hab with ⟨haF,hbF⟩ | h
    · exact prior.1 a haF b hbF x hx.1 y hy.1 hab hxy eqn
    · exact gaps x hx.1 y hy hxy (eqn ▸ h)
  · intro a ha b hb x hx y hy eqn
    rcases sum_label ha hb with ⟨haF,hbF⟩ | h
    · exact prior.2 a haF b hbF x hx.1 y hy.1 eqn
    · exact sums x hx y hy (eqn ▸ h)

/-- Inserting one mark at a missing gap above a designated tail endpoint keeps
that endpoint, gives a Sidon union, and costs at most two old finite-part
cardinalities plus one. -/
theorem one_mark_extension (F : Finset ℕ) {T : Set ℕ} {α : ℝ} {B t g m : ℕ}
    (old : IsSidon ((F : Set ℕ) ∪ T)) (phaseF : ∀ f ∈ F, nearParity α 0 f)
    (phaseT : ∀ x ∈ T, nearParity α 1 x) (phaseM : nearParity α 0 m)
    (bound : ∀ f ∈ F, f ≤ B) (far : 2*B < m) (ht : t ∈ T) (hg : 0 < g)
    (hm : m = t+g) (missing : ∀ x ∈ (F : Set ℕ) ∪ T, x+g ∉ (F : Set ℕ) ∪ T) :
    ∃ R : Finset ℕ, R.card ≤ 2*F.card+1 ∧ t ∈ T \ (R : Set ℕ) ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧ IsSidon (enlarged F m m ∪ (T \ (R : Set ℕ))) := by
  have hT : IsSidon T := restrict_sidon old (fun _ hz => Or.inr hz)
  have sep (f : ℕ) (hf : f ∈ F) : 2*f ≤ m := by have h := bound f hf; omega
  have up (f : ℕ) (hf : f ∈ F) (h : f+g ∈ T) : False := missing f (Or.inl hf) (Or.inr h)
  have down (f : ℕ) (hf : f ∈ F) (x : ℕ) (hx : x ∈ T) (he : x+g = f) : False :=
    missing x (Or.inr hx) (Or.inl (he.symm ▸ hf))
  obtain ⟨R,size,keep,loc,gaps,sums⟩ := protected_sum_gap_deletion hT F hg hm sep up down
  refine ⟨R,size,⟨ht,keep⟩,loc,glue R old phaseF phaseT phaseM phaseM bound le_rfl far
    (by omega) (fun _ _ _ _ _ => by omega) ?_ ?_⟩
  · intro x hx y hy hxy bad
    rcases Finset.mem_insert.mp bad with h | h
    · omega
    · exact gaps x hx y hy hxy ((Finset.mem_union.mp h).elim id id)
  · intro x hx y hy bad
    rcases Finset.mem_insert.mp bad with h | h
    · have hdouble : 2*m ∈ newSums F m := Finset.mem_insert_self _ _
      apply sums x hx y hy
      have he : 2*m = x+y := by omega
      exact he ▸ hdouble
    · exact sums x hx y hy ((Finset.mem_union.mp h).elim id id)

/-- Inserting a separated pair realizing a previously missing difference gives
a Sidon union after at most four old finite-part cardinalities plus three
deletions. Both inserted marks lie in the enlarged finite part. -/
theorem two_mark_extension (F : Finset ℕ) {T : Set ℕ} {α : ℝ} {B g m : ℕ}
    (old : IsSidon ((F : Set ℕ) ∪ T)) (phaseF : ∀ f ∈ F, nearParity α 0 f)
    (phaseT : ∀ x ∈ T, nearParity α 1 x) (phaseM : nearParity α 0 m)
    (phaseN : nearParity α 0 (m+g)) (bound : ∀ f ∈ F, f ≤ B)
    (far : 2*B < m) (width : B+g < m) (hg : 0 < g)
    (missing : ∀ x ∈ (F : Set ℕ) ∪ T, x+g ∉ (F : Set ℕ) ∪ T) :
    ∃ R : Finset ℕ, R.card ≤ 4*F.card+3 ∧ (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      IsSidon (enlarged F m (m+g) ∪ (T \ (R : Set ℕ))) := by
  have hT : IsSidon T := restrict_sidon old (fun _ hz => Or.inr hz)
  have sep (f : ℕ) (hf : f ∈ F) : 2*f ≤ m := by have h := bound f hf; omega
  have none {x y : ℕ} (hx : x ∈ (F : Set ℕ) ∪ T) (hy : y ∈ (F : Set ℕ) ∪ T)
      (hxy : x < y) (eqn : y-x = (m+g)-m) : False := by
    have he : y = x+g := by omega
    exact missing x hx (he ▸ hy)
  obtain ⟨R,size,loc,gaps,sums⟩ := pair_label_deletion hT F (m := m) (n := m+g)
    (by omega) sep (fun _ hx _ hy hxy => none (Or.inr hx) (Or.inr hy) hxy)
  exact ⟨R,size,loc,glue R old phaseF phaseT phaseM phaseN bound (by omega) far
    (by omega) (fun _ ha _ hb hab => none (Or.inl ha) (Or.inl hb) hab) gaps sums⟩

end W96QuarterExtension
