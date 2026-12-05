import Rule30WesternSeparation

/-! Equality of records from a known first return and distinct cyclic phases. -/

namespace W51.WesternRecordStructure

open W51.WesternSeparation

private theorem flip {a b R : ℕ} (h : Prefix a b R) : Prefix b a R :=
  fun r hr => (h r hr).symm

private theorem join {a b c R : ℕ} (ab : Prefix a b R) (bc : Prefix b c R) : Prefix a c R :=
  fun r hr => (ab r hr).trans (bc r hr)

private theorem orbit {d p R : ℕ} (h : Prefix d (d+p) R) (s k : ℕ) :
    Prefix (d+s) (d+s+k*p) R := by
  induction k with
  | zero => intro r _; simp
  | succ k ih =>
    have next := farther h (s+k*p)
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply join ih
    rwa [show d+(s+k*p)=d+s+k*p by omega,
      show d+p+(s+k*p)=d+s+k*p+p by omega] at next

-- Once a record repeats at any positive spacing, every eventual period
-- of this record process already applies at this starting distance.
private theorem pullback {d p D P R : ℕ} (positive : 0<p)
    (h : Prefix d (d+p) R) (eventual : Prefix D (D+P) R) : Prefix d (d+P) R := by
  let k := D*p
  have big : D≤k := Nat.le_mul_of_pos_right D positive
  have left : Prefix d (d+k) R := by simpa [k] using orbit h 0 D
  have right : Prefix (d+P) (d+k+P) R := by
    simpa only [show d+P+D*p=d+k+P by dsimp [k]; omega] using orbit h P D
  have middle := farther eventual (d+k-D)
  rw [show D+(d+k-D)=d+k by omega,show D+P+(d+k-D)=d+k+P by omega] at middle
  exact join (join left middle) (flip right)

/-- Distinct initial phases and the first return determine every equality of records. -/
theorem structure_of_onset (D P R : ℕ) (positive : 0<P)
    (onset : ∀ d, Prefix d (d+P) R ↔ D≤d)
    (apart : ∀ i j : Fin P, Prefix (D+i.val) (D+j.val) R → i=j) (d e : ℕ) :
    Prefix d e R ↔ d=e ∨ D≤d ∧ D≤e ∧ (d-D)%P=(e-D)%P := by
  have cycle := (onset D).mpr (Nat.le_refl _)
  have lower {a b : ℕ} (lt : a<b) (h : Prefix a b R) : D≤a := by
    have original : Prefix a (a+(b-a)) R := by rwa [show a+(b-a)=b by omega]
    exact (onset a).mp (pullback (by omega : 0<b-a) original cycle)
  have canonical (n : ℕ) (hn : D≤n) : Prefix (D+(n-D)%P) n R := by
    have sum := Nat.mod_add_div (n-D) P
    rw [Nat.mul_comm P ((n-D)/P)] at sum
    have o := orbit cycle ((n-D)%P) ((n-D)/P)
    rwa [show D+(n-D)%P+((n-D)/P)*P=n by omega] at o
  constructor
  · intro same
    by_cases equal : d=e
    · exact Or.inl equal
    have bounds : D≤d ∧ D≤e := by
      rcases lt_or_gt_of_ne equal with lt | lt
      · have h := lower lt same
        exact ⟨h,by omega⟩
      · have h := lower lt (flip same)
        exact ⟨by omega,h⟩
    let i : Fin P := ⟨(d-D)%P,Nat.mod_lt _ positive⟩
    let j : Fin P := ⟨(e-D)%P,Nat.mod_lt _ positive⟩
    have samePhase := apart i j (join (canonical d bounds.1) (join same (flip (canonical e bounds.2))))
    exact Or.inr ⟨bounds.1,bounds.2,congrArg Fin.val samePhase⟩
  · rintro (rfl | ⟨hd,he,equal⟩)
    · exact fun _ _ => rfl
    · have from_d := flip (canonical d hd)
      rw [equal] at from_d
      exact join from_d (canonical e he)

end W51.WesternRecordStructure
