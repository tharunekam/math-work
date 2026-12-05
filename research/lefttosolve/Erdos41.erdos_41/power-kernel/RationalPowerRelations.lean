module
prelude
public import RationalPowerEndpoints

@[expose] public section
namespace Erdos41.RationalPowerRelations
open RationalPowerEndpoints ExtremalCounts

/-- For disjoint balanced relations, minimum and maximum multiplicities
force p+q to fit on a single side. Unbalanced relations still require at
least p+q entries in total. Here the occupied exponent range is 0,…,d. -/
theorem normalized (p q d : Nat) (xs ys : List Nat)
    (hq : 0<q) (hp : q<p) (coprime : Nat.gcd p q=1) (gap : 0<d)
    (zero : 0∈xs) (greatest : d∈xs++ys)
    (bounded : ∀ a∈xs++ys, a≤d) (disjoint : ∀ a∈xs, a∉ys)
    (same : (xs.map (weight p q d)).sum=(ys.map (weight p q d)).sum) :
    p+q≤xs.length+ys.length ∧ (xs.length=ys.length → p+q≤xs.length) := by
  have low := min_count p q d xs ys coprime zero (disjoint _ zero) same
  rcases List.mem_append.mp greatest with left|right
  · have high := max_count p q d xs ys coprime left (disjoint _ left) bounded same
    have one := together xs 0 d (by omega)
    omega
  · have high := max_count p q d ys xs coprime right (fun h => disjoint _ h right)
      (fun a ha => by
        rcases List.mem_append.mp ha with y|x
        · exact bounded a (List.mem_append_right _ y)
        · exact bounded a (List.mem_append_left _ x)) same.symm
    constructor
    · exact Nat.add_le_add (Nat.le_trans low List.count_le_length)
        (Nat.le_trans high List.count_le_length)
    · intro eq
      apply Nat.le_trans (Nat.add_le_add low high)
      apply opposite (weight p q d) 0 d xs ys (increases p q d 0 d hq hp gap (Nat.le_refl d)) _ _ eq same
      · intro a ha
        by_cases h : a=0
        · subst a; exact Nat.le_refl _
        · exact Nat.le_of_lt (increases p q d 0 a hq hp (by omega)
            (bounded a (List.mem_append_right _ ha)))
      · intro a ha
        by_cases h : a=d
        · subst a; exact Nat.le_refl _
        · exact Nat.le_of_lt (increases p q d a d hq hp
            (by have := bounded a (List.mem_append_left _ ha); omega) (Nat.le_refl _))

private theorem factor (p q D low high e : Nat) (le : low≤e) (eh : e≤high) (hD : high≤D) :
    weight p q D e=(p^low*q^(D-high))*weight p q (high-low) (e-low) := by
  have ep : e=low+(e-low) := (Nat.add_sub_of_le le).symm
  have dq : D-e=(D-high)+((high-low)-(e-low)) := by omega
  have pows : p^e=p^low*p^(e-low) :=
    (congrArg (fun k => p^k) ep).trans (Nat.pow_add ..)
  have qs : q^(D-e)=q^(D-high)*q^((high-low)-(e-low)) :=
    (congrArg (fun k => q^k) dq).trans (Nat.pow_add ..)
  simp only [weight,pows,qs]
  ac_rfl

private theorem factor_sum (p q D low high : Nat) (xs : List Nat)
    (inside : ∀ e∈xs, low≤e ∧ e≤high) (hD : high≤D) :
    (xs.map (weight p q D)).sum=(p^low*q^(D-high))*
      ((xs.map (fun e => e-low)).map (weight p q (high-low))).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have b := inside e (by simp)
    have sub := ih (fun y hy => inside y (List.mem_cons_of_mem e hy))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,sub,factor p q D low high e b.1 b.2 hD]

/-- All disjoint nontrivial relations on powers of any reduced rational
p/q have total multiplicity at least p+q; in a balanced relation even a
single side has length at least p+q. The common denominator exponent D
can be chosen strictly above every occupied exponent. -/
theorem budget (p q D : Nat) (xs ys : List Nat) (hq : 0<q) (hp : q<p)
    (coprime : Nat.gcd p q=1) (nonempty : xs++ys≠[])
    (bounded : ∀ a∈xs++ys, a≤D) (disj : ∀ a∈xs, a∉ys)
    (same : (xs.map (weight p q D)).sum=(ys.map (weight p q D)).sum) :
    p+q≤xs.length+ys.length ∧ (xs.length=ys.length → p+q≤xs.length) := by
  let low:=(xs++ys).min nonempty
  let high:=(xs++ys).max nonempty
  have hl : low∈xs++ys := List.min_mem nonempty
  have hh : high∈xs++ys := List.max_mem nonempty
  have inside (e : Nat) (he : e∈xs++ys) : low≤e ∧ e≤high :=
    ⟨List.min_le_of_mem he,List.le_max_of_mem he⟩
  have both : xs≠[] ∧ ys≠[] := by
    have positive (us : List Nat) (ne : us≠[]) : 0<(us.map (weight p q D)).sum := by
      cases us with
      | nil => contradiction
      | cons u us =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (Nat.lt_trans hq hp)) (Nat.pow_pos hq)) _
    constructor
    · intro e
      subst xs
      have ny : ys≠[] := by simpa using nonempty
      have z := positive ys ny
      simp at same
      omega
    · intro e
      subst ys
      have nx : xs≠[] := by simpa using nonempty
      have z := positive xs nx
      simp at same
      omega
  have lt : low<high := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil xs both.1
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil ys both.2
    have ax := inside a (List.mem_append_left _ ha)
    have bx := inside b (List.mem_append_right _ hb)
    have ne : a≠b := fun h => disj a ha (h ▸ hb)
    omega
  let left:=xs.map (fun e => e-low)
  let right:=ys.map (fun e => e-low)
  have img : left++right=(xs++ys).map (fun e => e-low) :=
    (List.map_append ..).symm
  have end_ : high-low∈left++right := by rw [img]; exact List.mem_map.mpr ⟨high,hh,rfl⟩
  have start : 0∈left++right := by rw [img]; exact List.mem_map.mpr ⟨low,hl,by simp⟩
  have bounds (a : Nat) (ha : a∈left++right) : a≤high-low := by
    rw [img] at ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact Nat.sub_le_sub_right (inside e he).2 low
  have dis (a : Nat) (ha : a∈left) (hb : a∈right) : False := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,sameVal⟩ := List.mem_map.mp hb
    have uB := inside u (List.mem_append_left _ hu)
    have vB := inside v (List.mem_append_right _ hv)
    have eq : u=v := by omega
    exact disj u hu (eq ▸ hv)
  rw [factor_sum p q D low high xs (fun e he => inside e (List.mem_append_left _ he)) (bounded _ hh),
      factor_sum p q D low high ys (fun e he => inside e (List.mem_append_right _ he)) (bounded _ hh)] at same
  have cleared := Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.pow_pos (Nat.lt_trans hq hp)) (Nat.pow_pos hq)) same
  have leX : left.length=xs.length := List.length_map ..
  have leY : right.length=ys.length := List.length_map ..
  rcases List.mem_append.mp start with sl|sr
  · have done_ := normalized p q (high-low) left right hq hp coprime (by omega) sl end_ bounds dis cleared
    exact ⟨by omega,by intro h; have := done_.2 (by omega); omega⟩
  · have flip (a : Nat) (ha : a∈right++left) : a∈left++right := by
      simpa [List.mem_append,or_comm] using ha
    have en : high-low∈right++left := by simpa [List.mem_append,or_comm] using end_
    have done_ := normalized p q (high-low) right left hq hp coprime (by omega) sr en
      (fun a ha => bounds a (flip a ha)) (fun a ha hb => dis a hb ha) cleared.symm
    exact ⟨by omega,by intro h; have := done_.2 (by omega); omega⟩

end Erdos41.RationalPowerRelations
#print axioms Erdos41.RationalPowerRelations.budget
