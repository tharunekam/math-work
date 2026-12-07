module
prelude
public import TwoLiftEndpoints

public section

namespace Erdos39.TwoLiftGap

private theorem polynomial_congr {p i a : Int} (he : i%p=a%p) :
    polynomial i%p=polynomial a%p := by
  have hsq : (i*i)%p=(a*a)%p := by
    rw [Int.mul_emod i i p, Int.mul_emod a a p, he]
  have hfour : (4*(i*i))%p=(4*(a*a))%p := by
    rw [Int.mul_emod 4 (i*i) p, Int.mul_emod 4 (a*a) p, hsq]
  unfold polynomial
  rw [Int.add_emod (4*(i*i)) i p, Int.add_emod (4*(a*a)) a p, hfour,he]

private theorem low_congr {p i a : Int} (u : Int) (he : i%p=a%p) :
    low p u i%p=low p u a%p := by
  have hd : p∣2*p := ⟨2,Int.mul_comm 2 p⟩
  unfold low
  rw [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd]
  exact (Int.emod_sub_cancel_right u).mpr (polynomial_congr he)

private theorem digit_nonnegative (p u i : Int) (hp : 0<p) : 0≤low p u i :=
  Int.emod_nonneg _ (by omega)

private theorem either_lift {p i : Int} (hi : 0≤i) (his : i<2*p) :
    i%p=i ∨ i%p=i-p := by
  by_cases h : i<p
  · exact Or.inl (Int.emod_eq_of_lt hi h)
  · have hlow := Int.emod_eq_of_lt (a:=i-p) (b:=p) (by omega) (by omega)
    rw [Int.sub_emod_right] at hlow
    exact Or.inr hlow

/-- In any arc of width at most p, one free residue class contributes at most
one physical rank in the doubled interval. -/
theorem unique_lift {p u i a : Int} (hp : 0<p) (hodd : p%2=1)
    (hi : 0≤i) (hi' : i<2*p) (ha : 0≤a) (ha' : a<2*p)
    (hxi : low p u i<p) (hxa : low p u a<p) (he : i%p=a%p) : i=a := by
  have hlow := low_congr u he
  rw [Int.emod_eq_of_lt (digit_nonnegative _ _ _ hp) hxi,
      Int.emod_eq_of_lt (digit_nonnegative _ _ _ hp) hxa] at hlow
  have hpar₁ := parity_mark (c:=0) (by decide) p u i
  have hpar₂ := parity_mark (c:=0) (by decide) p u a
  simp only [mark, Int.zero_mul, Int.zero_add] at hpar₁ hpar₂
  have hpar : i%2=a%2 := (Int.emod_sub_cancel_right u).mp (by omega)
  rcases either_lift hi hi' with h|h <;> rcases either_lift ha ha' with k|k <;> omega

/-- For any family of lifted arcs allocating disjoint residue classes to
different blocks, an equal difference between successive or nonsuccessive
selected ranks identifies the block and both ordered physical endpoints. -/
theorem allocated_pair_unique {B : Type} {p : Nat} {c : Int}
    (hp : ∀ d : Nat, d∣p → d=1 ∨ d=p) (hp8 : 8<p) (hodd : (p:Int)%2=1)
    (hc : 0<c) (hce : c%2=0) (hcp : c≤(p:Int))
    (origin : B → Int) (chosen : B → Int → Prop)
    (hrank : ∀ {k i}, chosen k i → 0≤i ∧ i<2*(p:Int))
    (hdigit : ∀ {k i}, chosen k i → low p (origin k) i<c)
    (hdisjoint : ∀ {k l i a}, chosen k i → chosen l a → i%(p:Int)=a%(p:Int) → k=l)
    {k l : B} {i j a b : Int} (hi : chosen k i) (hj : chosen k j)
    (ha : chosen l a) (hb : chosen l b) (hi' : j<i)
    (he : mark c p (origin k) i-mark c p (origin k) j =
      mark c p (origin l) a-mark c p (origin l) b) :
    k=l ∧ i=a ∧ j=b := by
  have hpz : 0<(p:Int) := by omega
  have low_lt : ∀ {s x}, chosen s x → low p (origin s) x<(p:Int) := by
    intro s x hx
    have := hdigit hx
    omega
  have hdist : i%(p:Int)≠j%(p:Int) := by
    intro eq
    have h := unique_lift hpz hodd (hrank hi).1 (hrank hi).2 (hrank hj).1
      (hrank hj).2 (low_lt hi) (low_lt hj) eq
    omega
  have diff_bounds : ∀ {s x y}, chosen s x → chosen s y →
      -c<low p (origin s) x-low p (origin s) y ∧
      low p (origin s) x-low p (origin s) y<c := by
    intro s x y hx hy
    have := hdigit hx
    have := hdigit hy
    have := digit_nonnegative (p:Int) (origin s) x hpz
    have := digit_nonnegative (p:Int) (origin s) y hpz
    omega
  obtain ⟨h₁,h₂⟩ := endpoint_classes_prime hp hp8 (by omega) hce hdist
    (diff_bounds hi hj) (diff_bounds ha hb) he
  have hkl := hdisjoint hi ha h₁
  subst l
  refine ⟨rfl,?_,?_⟩
  · exact unique_lift hpz hodd (hrank hi).1 (hrank hi).2 (hrank ha).1 (hrank ha).2
      (low_lt hi) (low_lt ha) h₁
  · exact unique_lift hpz hodd (hrank hj).1 (hrank hj).2 (hrank hb).1 (hrank hb).2
      (low_lt hj) (low_lt hb) h₂

end Erdos39.TwoLiftGap
