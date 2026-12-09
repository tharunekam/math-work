import W57NearUnitQuantization

namespace W57.NearUnitQuantization

noncomputable def directionDot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im

private lemma dot_add (z x y : ℂ) :
    directionDot (z+x) y=directionDot z y+directionDot x y := by
  simp only [directionDot,Complex.add_re,Complex.add_im]; ring

private lemma normSq_add_dot (z x : ℂ) :
    Complex.normSq (z+x)=Complex.normSq z+Complex.normSq x+2*directionDot z x := by
  simp only [directionDot,Complex.normSq_apply,Complex.add_re,Complex.add_im]; ring

/-- Along paths of unit steps, q times squared length is integral whenever 2q times
the inner product of every pair of signed step directions is integral.
The factor two is essential for the sharp one-level threshold. -/
theorem quantized_of_walk {ι : Type*} (P : ι → ℂ) (S : Set ℂ) (q : ℕ)
    (hunit : ∀ z∈S, ‖z‖=1)
    (hGram : ∀ x∈S, ∀ y∈S, ∃ k : ℤ, (2*(q:ℝ))*directionDot x y=(k:ℝ))
    {i j : ι} (h : Relation.ReflTransGen (fun i j => P j-P i∈S) i j) :
    ∃ k : ℤ, (q:ℝ)*dist (P i) (P j)^2=(k:ℝ) := by
  have aux : (∃ k : ℤ, (q:ℝ)*Complex.normSq (P j-P i)=(k:ℝ)) ∧
      ∀ y∈S, ∃ k : ℤ, (2*(q:ℝ))*directionDot (P j-P i) y=(k:ℝ) := by
    induction h with
    | refl => 
      refine ⟨⟨0,by simp⟩,?_⟩
      intro z hz
      exact ⟨0,by simp [directionDot]⟩
    | @tail v w _ hvw ih => 
      rcases ih with ⟨⟨k,hk⟩,hs⟩
      let x := P w-P v
      have hx : x∈S := hvw
      have hn : Complex.normSq x=1 := by rw [Complex.normSq_eq_norm_sq,hunit x hx,one_pow]
      have sum : P w-P i=(P v-P i)+x := by dsimp [x]; abel
      rw [sum,normSq_add_dot,hn]
      obtain ⟨l,hl⟩ := hs x hx
      refine ⟨⟨k+(q:ℤ)+l,?_⟩,?_⟩
      · push_cast
        linear_combination hk+hl
      · intro z hz
        obtain ⟨a,ha⟩ := hs z hz
        obtain ⟨b,hb⟩ := hGram x hx z hz
        exact ⟨a+b,by rw [dot_add,mul_add,ha,hb,Int.cast_add]⟩
  rw [dist_comm,dist_eq_norm,←Complex.normSq_eq_norm_sq]
  exact aux.1

/-- A near-unit triple lying in one connected unit-direction family with denominator
q is exactly equilateral beyond the arithmetic cutoff. -/
theorem triangle_of_gram_walks {ι : Type*} (P : ι → ℂ) (S : Set ℂ)
    {q : ℕ} {D : ℝ} (hq : 0 < q) (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D)
    (hunit : ∀ z∈S, ‖z‖=1)
    (hGram : ∀ x∈S, ∀ y∈S, ∃ k : ℤ, (2*(q:ℝ))*directionDot x y=(k:ℝ))
    {a b c : ι} (ab : 1 ≤ dist (P a) (P b) ∧ dist (P a) (P b) ≤ 1+8/D)
    (ac : 1 ≤ dist (P a) (P c) ∧ dist (P a) (P c) ≤ 1+8/D)
    (bc : 1 ≤ dist (P b) (P c) ∧ dist (P b) (P c) ≤ 1+8/D)
    (rab : Relation.ReflTransGen (fun i j => P j-P i∈S) a b)
    (rac : Relation.ReflTransGen (fun i j => P j-P i∈S) a c)
    (rbc : Relation.ReflTransGen (fun i j => P j-P i∈S) b c) :
    dist (P a) (P b)=1 ∧ dist (P b) (P c)=1 ∧ dist (P a) (P c)=1 :=
  exact_triangle hq hD ⟨ab.1,ab.2,quantized_of_walk P S q hunit hGram rab⟩
    ⟨ac.1,ac.2,quantized_of_walk P S q hunit hGram rac⟩
    ⟨bc.1,bc.2,quantized_of_walk P S q hunit hGram rbc⟩

#print axioms quantized_of_walk
#print axioms triangle_of_gram_walks

end W57.NearUnitQuantization
