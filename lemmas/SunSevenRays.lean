import SunOddGrid

/-! Every prescribed seven-mod-eight input is either explicitly represented
below the cutoff or has three positive, pairwise inert-separated residuals. -/

namespace SunSevenRays
open SunRayInert

/-- A representation using odd restricted roots, a special case of Sun’s representations. -/
def Represented (n : Nat) : Prop := ∃ b d x y, n=9^b+25^d+x^2+y^2

private structure Witness where
  b : Nat
  d : Nat
  x : Nat
  y : Nat
  deriving Inhabited

private def small : Array Witness := #[
  ⟨0,0,1,2⟩, ⟨0,0,2,3⟩, ⟨1,0,2,3⟩, ⟨0,0,2,5⟩, ⟨0,0,1,6⟩, ⟨0,0,3,6⟩,
  ⟨0,0,2,7⟩, ⟨0,0,5,6⟩, ⟨0,1,3,6⟩, ⟨0,1,2,7⟩, ⟨0,0,2,9⟩, ⟨1,0,2,9⟩,
  ⟨0,0,1,10⟩, ⟨0,0,3,10⟩, ⟨0,0,6,9⟩, ⟨0,0,2,11⟩, ⟨0,1,3,10⟩, ⟨0,1,6,9⟩,
  ⟨0,0,7,10⟩, ⟨0,0,6,11⟩, ⟨1,0,6,11⟩, ⟨0,0,2,13⟩, ⟨0,0,9,10⟩, ⟨1,0,9,10⟩,
  ⟨0,0,1,14⟩, ⟨0,0,3,14⟩, ⟨1,0,3,14⟩, ⟨0,0,5,14⟩, ⟨0,0,2,15⟩, ⟨1,0,2,15⟩,
  ⟨0,0,7,14⟩, ⟨0,1,2,15⟩, ⟨0,0,6,15⟩, ⟨0,0,10,13⟩, ⟨0,0,9,14⟩, ⟨0,1,6,15⟩,
  ⟨0,0,2,17⟩, ⟨0,1,9,14⟩, ⟨1,1,9,14⟩, ⟨0,0,11,14⟩, ⟨0,0,1,18⟩, ⟨0,0,3,18⟩,
  ⟨0,1,11,14⟩, ⟨0,0,5,18⟩, ⟨0,1,3,18⟩, ⟨0,0,2,19⟩, ⟨0,0,7,18⟩, ⟨1,0,7,18⟩,
  ⟨0,0,10,17⟩, ⟨0,0,6,19⟩, ⟨0,0,9,18⟩, ⟨0,1,10,17⟩, ⟨0,0,14,15⟩, ⟨0,1,9,18⟩,
  ⟨1,1,9,18⟩, ⟨0,0,2,21⟩, ⟨1,0,2,21⟩, ⟨0,0,10,19⟩, ⟨0,1,2,21⟩, ⟨0,0,6,21⟩,
  ⟨0,0,1,22⟩, ⟨0,0,3,22⟩, ⟨0,1,6,21⟩, ⟨0,0,5,22⟩, ⟨0,1,3,22⟩, ⟨1,1,3,22⟩,
  ⟨0,0,2,23⟩, ⟨0,0,10,21⟩, ⟨0,0,15,18⟩, ⟨0,0,14,19⟩, ⟨0,0,6,23⟩, ⟨0,1,15,18⟩,
  ⟨0,1,14,19⟩, ⟨0,1,6,23⟩, ⟨1,1,6,23⟩, ⟨0,0,11,22⟩, ⟨0,0,17,18⟩, ⟨1,0,17,18⟩,
  ⟨0,0,2,25⟩]

private theorem small_check (i : Fin 79) :
    let w := small[i.val]!
    8*i.val+7=9^w.b+25^w.d+w.x^2+w.y^2 := by
  revert i
  decide +kernel

/-- All 79 seven-mod-eight inputs below the large-input threshold. -/
theorem small_represented {n : Nat} (hn : n%8=7) (lt : n<634) : Represented n := by
  let i : Fin 79 := ⟨n/8,by omega⟩
  let w := small[i.val]!
  refine ⟨w.b,w.d,w.x,w.y,?_⟩
  have h := small_check i
  exact (show n=8*i.val+7 by dsimp [i]; omega).trans h

/-- Three sums use one fixed first square and second squares 1,25,625.
Every residual is a positive number congruent to 5 mod 8 and free of 3. -/
def Triple (n b r s t : Nat) : Prop :=
  b≤1 ∧ n=9^b+1+r ∧ n=9^b+25+s ∧ n=9^b+625+t ∧
  r%8=5 ∧ s%8=5 ∧ t%8=5 ∧ ¬3∣r ∧ ¬3∣s ∧ ¬3∣t ∧
  Separated r s ∧ Separated r t ∧ Separated s t ∧
  (Clear (r*s*t) ↔ Clear r ∧ Clear s ∧ Clear t)

/-- Uniform selection at an independently prescribed input. Choose first root
3 when n is 2 mod 3 and 1 otherwise. All three second roots are odd. -/
theorem select {n : Nat} (hn : n%8=7) (large : 634≤n) :
    ∃ b r s t, Triple n b r s t := by
  let b : Nat := if n%3=2 then 1 else 0
  let X := 9^b
  let r := n-(X+1)
  let s := n-(X+25)
  let t := n-(X+625)
  have chosen : (b=1 ∧ X=9 ∧ n%3=2) ∨ (b=0 ∧ X=1 ∧ n%3≠2) := by
    by_cases e : n%3=2 <;> simp [X,b,e]
  have smallX : X≤9 := by omega
  have eqr : n=X+1+r := by dsimp [r]; omega
  have eqs : n=X+25+s := by dsimp [s]; omega
  have eqt : n=X+625+t := by dsimp [t]; omega
  have units : ¬3∣r ∧ ¬3∣s ∧ ¬3∣t := by rcases chosen with h|h <;> omega
  have sep (p) (prime : PrimeByDivisors p) (hp : p%4=3) (ne : p≠3) :
      SunOddGrid.AtMostOne p r s t := by
    simpa only [r,s,t,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using
      (SunOddGrid.row_and_column (n:=n) prime hp ne 0 0 0 0).1 X
        (by simp only [Nat.pow_zero,Nat.mul_one]; omega)
  have rs : Separated r s := by
    rintro p ⟨prime,hp,div⟩ h
    exact (sep p prime hp (fun e => units.1 (e ▸ div))).1 div h
  have rt : Separated r t := by
    rintro p ⟨prime,hp,div⟩ h
    exact (sep p prime hp (fun e => units.1 (e ▸ div))).2.1 div h
  have st : Separated s t := by
    rintro p ⟨prime,hp,div⟩ h
    exact (sep p prime hp (fun e => units.2.1 (e ▸ div))).2.2 div h
  refine ⟨b,r,s,t,by omega,eqr,eqs,eqt,?_,?_,?_,units.1,units.2.1,units.2.2,
    rs,rt,st,separated_product_criterion rs rt st⟩ <;> rcases chosen with h|h <;> omega

/-- Every seven-mod-eight input either has a displayed small witness or admits
three residuals with disjoint inert prime supports and the coupled product test. -/
theorem all_inputs {n : Nat} (hn : n%8=7) :
    Represented n ∨ ∃ b r s t, Triple n b r s t := by
  by_cases smallInput : n<634
  · exact Or.inl (small_represented hn smallInput)
  · exact Or.inr (select hn (by omega))

/-- If the two-inert-prime obstruction holds at all feasible odd-root offsets,
then at least six different inert primes are required on the selected triple.
The classical two-squares criterion and the one-mod-four companion lemma give
this obstruction at each nonrepresentable, positive one-mod-four residual. -/
theorem six_prime_spectrum {n : Nat} (hn : n%8=7)
    (obstructions : ∀ b d r, n=9^b+25^d+r → r%4=1 →
      ∃ p q, p≠q ∧ InertFactor p r ∧ InertFactor q r) :
    Represented n ∨ ∃ b r s t, ∃ xs : List Nat, Triple n b r s t ∧ xs.length=6 ∧ xs.Nodup ∧
      ∀ p ∈ xs, InertFactor p r ∨ InertFactor p s ∨ InertFactor p t := by
  rcases all_inputs hn with smallInput | ⟨b,r,s,t,cert⟩
  · exact Or.inl smallInput
  · right
    have keep := cert
    obtain ⟨_,er,es,et,mr,ms,mt,_,_,_,rs,rt,st,_⟩ := cert
    obtain ⟨p,q,pq,pr,qr⟩ := obstructions b 0 r (by simpa using er) (by omega)
    obtain ⟨u,v,uv,us,vs⟩ := obstructions b 1 s (by simpa using es) (by omega)
    obtain ⟨w,z,wz,wt,zt⟩ := obstructions b 2 t (by simpa using et) (by omega)
    have px : ∀ a ∈ [p,q], InertFactor a r := by
      intro a mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> assumption
    have py : ∀ a ∈ [u,v], InertFactor a s := by
      intro a mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> assumption
    have pz : ∀ a ∈ [w,z], InertFactor a t := by
      intro a mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> assumption
    refine ⟨b,r,s,t,([p,q]++[u,v])++[w,z],keep,rfl,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_append.mpr ⟨by simpa,by simpa,?_⟩,by simpa,?_⟩
      · rintro a ha c hc rfl
        exact rs a (px a ha) (py a hc).2.2
      · rintro a ha c hc rfl
        rcases List.mem_append.mp ha with h | h
        · exact rt a (px a h) (pz a hc).2.2
        · exact st a (py a h) (pz a hc).2.2
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (px a h)
        · exact Or.inr (Or.inl (py a h))
      · exact Or.inr (Or.inr (pz a h))

end SunSevenRays
