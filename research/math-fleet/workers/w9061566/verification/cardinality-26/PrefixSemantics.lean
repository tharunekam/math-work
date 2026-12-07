module
public import PrefixCutoff

@[expose] public section
namespace Erdos28.PrefixCutoff

theorem points_iff (c : Nat → Bool) (n a : Nat) :
    a ∈ (follow c n).points ↔ a < n ∧ c a = true := by
  induction n with
  | zero => simp [follow, empty]
  | succ n ih =>
    cases h : c n with
    | false =>
      simp only [follow,h,Bool.false_eq_true, ↓reduceIte,ih]
      constructor
      · intro ha; exact ⟨by omega, ha.2⟩
      · intro ha
        have ne : a ≠ n := by intro e; subst a; simp [h] at ha
        exact ⟨by omega, ha.2⟩
    | true =>
      simp only [follow, h, ↓reduceIte, insert, List.mem_cons, ih]
      constructor
      · rintro (rfl | ha)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, ha.2⟩
      · intro ha
        by_cases e : a = n
        · exact Or.inl e
        · exact Or.inr ⟨by omega, ha.2⟩

theorem points_nodup (c : Nat → Bool) (n : Nat) : (follow c n).points.Nodup := by
  induction n with
  | zero => simp [follow, empty]
  | succ n ih =>
    cases h : c n with
    | false => simpa only [follow,h,Bool.false_eq_true, ↓reduceIte] using ih
    | true => simp [follow,h,insert,ih,points_iff]

theorem bit_single (i j : Nat) : (1 <<< i).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem mask_iff (c : Nat → Bool) (n a : Nat) :
    (follow c n).mask.testBit a = true ↔ a ∈ (follow c n).points := by
  induction n with
  | zero => simp [follow,empty]
  | succ n ih =>
    cases h : c n with
    | false => simpa [follow,h] using ih
    | true =>
      simp only [follow,h, ↓reduceIte,insert,Nat.testBit_or,
        Bool.or_eq_true,List.mem_cons,ih,bit_single]
      grind

theorem sums_iff (c : Nat → Bool) (n s : Nat) :
    (follow c n).sums.testBit s = true ↔
      ∃ a ∈ (follow c n).points, ∃ b ∈ (follow c n).points, a+b = s := by
  induction n with
  | zero => simp [follow,empty]
  | succ n ih =>
    cases h : c n with
    | false => simpa [follow,h] using ih
    | true =>
      simp only [follow,h, ↓reduceIte,insert,Nat.testBit_or, Bool.or_eq_true,
        bit_single,ih,List.mem_cons]
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,mask_iff]
      constructor
      · rintro ((⟨a,ha,b,hb,hs⟩ | ⟨hs,hl⟩) | hs)
        · exact ⟨a,Or.inr ha,b,Or.inr hb,hs⟩
        · exact ⟨n,Or.inl rfl,s-n,Or.inr hl,by omega⟩
        · exact ⟨n,Or.inl rfl,n,Or.inl rfl,by omega⟩
      · rintro ⟨a,ha,b,hb,hs⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inr (by omega)
        · exact Or.inl (Or.inr ⟨by omega, by rwa [show s-n=b by omega]⟩)
        · exact Or.inl (Or.inr ⟨by omega, by rwa [show s-n=a by omega]⟩)
        · exact Or.inl (Or.inl ⟨a,ha,b,hb,hs⟩)

theorem covering_step_of_sum (c : Nat → Bool) (i : Nat)
    (h : ∃ a, c a = true ∧ ∃ b, c b = true ∧ a+b=i) : coversStep c i := by
  obtain ⟨a,ha,b,hb,hs⟩ := h
  by_cases ea : a=i
  · exact Or.inl (ea ▸ ha)
  by_cases eb : b=i
  · exact Or.inl (eb ▸ hb)
  exact Or.inr ((sums_iff c i i).mpr
    ⟨a,(points_iff c i a).mpr ⟨by omega,ha⟩,b,(points_iff c i b).mpr ⟨by omega,hb⟩,hs⟩)

theorem countHits_total (sums n : Nat) (xs : List Nat) :
    (countHits sums n xs).1 = (xs.filter (fun a => sums.testBit (n+a))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : sums.testBit (n+a) <;> simp [countHits, h, ih]

theorem countHits_odd (sums n : Nat) (xs : List Nat) :
    (countHits sums n xs).2 =
    (xs.filter (fun a => sums.testBit (n+a) && decide ((n+a)%2 = 1))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : sums.testBit (n+a) with
    | false => simp [countHits, h, ih]
    | true =>
      rcases Nat.mod_two_eq_zero_or_one (n+a) with e | e <;>
        simp [countHits, h, e, ih]

end Erdos28.PrefixCutoff
