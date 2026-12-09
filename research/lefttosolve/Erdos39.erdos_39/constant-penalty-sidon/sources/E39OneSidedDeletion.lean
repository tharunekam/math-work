import E39PhysicalPrimeOwners

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- Two large labels are adjacent when they occur on opposite sides of an
original nontrivial ordered collision. The small labels may be any eligible labels. -/
def Edge (F : Coordinates) (P : ℕ → Prop) (a c : ℕ) : Prop :=
  P a ∧ P c ∧ ∃ b d, P b ∧ P d ∧ F.height b≤F.height a ∧ F.height d≤F.height c ∧
    F.word a+F.word b=F.word c+F.word d ∧
    ¬((F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c))

theorem edge_symm {F : Coordinates} {P : ℕ → Prop} {a c : ℕ} (h : Edge F P a c) :
    Edge F P c a := by
  obtain ⟨pa,pc,b,d,pb,pd,ba,dc,eq,nt⟩ := h
  refine ⟨pc,pa,d,b,pd,pb,dc,ba,eq.symm,?_⟩
  rintro (⟨ca,db⟩|⟨cb,da⟩)
  · exact nt (Or.inl ⟨ca.symm,db.symm⟩)
  · exact nt (Or.inr ⟨da.symm,cb.symm⟩)

theorem edge_distinct {F : Coordinates} {P : ℕ → Prop} {a c : ℕ} (h : Edge F P a c) : a≠c := by
  obtain ⟨_,_,b,d,_,_,_,_,eq,nt⟩ := h
  rintro rfl
  exact nt (Or.inl ⟨rfl,by omega⟩)

theorem edge_same_height {F : Coordinates} {P : ℕ → Prop}
    (pos : ∀ j, 0<F.q j) (valid : ∀ p, P p → F.valid p)
    {a c : ℕ} (h : Edge F P a c) : F.height a=F.height c := by
  obtain ⟨pa,pc,b,d,pb,pd,ba,dc,eq,_⟩ := h
  exact (F.collision_coordinates pos (valid a pa) (valid b pb) (valid c pc) (valid d pd) ba dc eq).2.1

/-- Any independent choice of large labels at each height gives Sidon words.
Small labels in the defining graph can range over the entire original family. -/
theorem independent_sidon {F : Coordinates} {P R : ℕ → Prop}
    (included : ∀ a, R a → P a) (independent : ∀ a c, R a → R c → ¬Edge F P a c)
    {a b c d : ℕ} (pa : R a) (pb : R b) (pc : R c) (pd : R d)
    (same : F.word a+F.word b=F.word c+F.word d) :
    (F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c) := by
  have stable (x : ℕ) (hx : R x) : F.survives R x := by
    refine ⟨hx,?_⟩
    rintro ⟨y,z,t,hy,hz,ht,xy,tz,eq,nt⟩
    exact independent x z hx hz ⟨included x hx,included z hz,y,t,included y hy,
      included t ht,xy,tz,eq,nt⟩
  exact F.survivors_sidon R (stable a pa) (stable b pb) (stable c pc) (stable d pd) same

def removed (F : Coordinates) (P : ℕ → Prop) (a : ℕ) : Prop := ∃ c<a, Edge F P a c
def oneSide (F : Coordinates) (P : ℕ → Prop) (a : ℕ) : Prop := P a ∧ ¬removed F P a

theorem original_survives {F : Coordinates} {P : ℕ → Prop} {a : ℕ}
    (h : F.survives P a) : oneSide F P a := by
  refine ⟨h.1,?_⟩
  rintro ⟨c,_,_,pc,b,d,pb,pd,ba,dc,eq,nt⟩
  exact h.2 ⟨b,c,d,pb,pc,pd,ba,dc,eq,nt⟩

theorem one_side_independent {F : Coordinates} {P : ℕ → Prop} {a c : ℕ}
    (pa : oneSide F P a) (pc : oneSide F P c) : ¬Edge F P a c := by
  intro edge
  rcases lt_or_gt_of_ne (edge_distinct edge) with ac | ca
  · exact pc.2 ⟨a,ac,edge_symm edge⟩
  · exact pa.2 ⟨c,ca,edge⟩

theorem one_side_sidon {F : Coordinates} {P : ℕ → Prop} {a b c d : ℕ}
    (pa : oneSide F P a) (pb : oneSide F P b) (pc : oneSide F P c) (pd : oneSide F P d)
    (same : F.word a+F.word b=F.word c+F.word d) :
    (F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c) :=
  independent_sidon (fun _ h => h.1) (fun _ _ ha hc => one_side_independent ha hc) pa pb pc pd same

/-- A strict larger owner can only have the negative completion. -/
theorem negative_only (q r u v a d : ℤ) (rp : 0<r) (vp : 0<v) (test : ℤ → ℤ → Prop) :
    (∃ z ∈ completions q r u v a d, test z.1 z.2 ∧ z.2<a) ↔
      test (recover q r u v a d (-1)).1 (recover q r u v a d (-1)).2 := by
  have positive := mul_pos rp vp
  have no : ¬(recover q r u v a d 1).2<a := by
    change ¬a+1*r*v<a
    rw [one_mul]
    linarith
  have yes : (recover q r u v a d (-1)).2<a := by
    change a+(-1)*r*v<a
    rw [neg_one_mul,neg_mul]
    linarith
  constructor
  · rintro ⟨z,h,pass,smaller⟩
    simp only [completions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact False.elim (no smaller)
    · exact pass
  · intro pass
    exact ⟨_,by simp [completions],pass,yes⟩

noncomputable def oneSideRow (F : Coordinates) (P : ℕ → Prop) (large : ℕ → Finset ℕ)
    (small : ℕ → List ℕ) (cap : ℕ → ℕ) (k s : ℕ) : Finset ℕ :=
  testedRow F large small cap k s (fun a d b c => Physical F P k s a d b c ∧ c<(a:ℤ))

/-- Counting only the larger high label retains every removal needed for Sidon,
and every counted owner witnesses a real nontrivial word sum. -/
theorem one_side_exact {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap) (a : ℕ) :
    removed F P a ↔ ∃ s≤F.height a, a∈oneSideRow F P large small cap (F.height a) s := by
  classical
  constructor
  · rintro ⟨c,lt,pa,pc,b,d,pb,pd,ba,dc,eq,nt⟩
    have physical := physical_of_collision G pa pb pc pd ba dc eq nt
    have lower : (c:ℤ)<a := by exact_mod_cast lt
    refine ⟨F.height b,ba,?_⟩
    apply testedRow_of_collision G pa pb pc pd ba dc eq nt
    exact ⟨physical,lower⟩
  · rintro ⟨s,sk,mem⟩
    obtain ⟨_,u,hu,v,hv,d,hd,nz,div,z,hz,h,lt⟩ := Finset.mem_filter.mp mem
    have low : z.2.toNat<a := by
      have hh := h.nonnegative_right
      omega
    refine ⟨z.2.toNat,low,h.large_left,h.large_right,z.1.toNat,d,h.small_left,h.small_right,
      ?_,?_,h.same_words,h.different⟩
    · rw [h.height_b]
      exact sk
    · rw [h.height_d,h.height_c]
      exact sk

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.edge_symm
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.edge_same_height
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.independent_sidon
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.original_survives
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.one_side_sidon
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.negative_only
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.one_side_exact
