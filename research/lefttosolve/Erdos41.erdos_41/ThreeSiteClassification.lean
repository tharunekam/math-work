module
prelude
public import ThreeSiteObstructions
public import SevenPairClassification

@[expose] public section
namespace Erdos41.ThreeSiteClassification
open PrefixTransplant
open SevenPairClassification (choose encode)

private theorem lift_together {A : Nat → Prop} (s x y z a b c d : Nat) (hs : A s)
    (xy : x<y) (yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b) (hc : c=x ∨ A c) (hd : d=x ∨ A d)
    (eq : y+z+a=b+c+d) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  obtain ⟨id,d₀,hd₀,rfl⟩ := encode s x d hs hd
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  have ld := below d₀ hd₀
  cases ia <;> cases ib <;> cases ic <;> cases id <;> simp only [choose] at eq
  · exact False.elim (pair (.together a₀ b₀ c₀ d₀ ha₀ hb₀ hc₀ hd₀ (by omega)))
  · exact .minus1_plus1_plus1 a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)
  · exact .minus1_plus1_plus1 a₀ b₀ d₀ ha₀ hb₀ hd₀ (by omega)
  · exact .minus2_plus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)
  · exact .minus1_plus1_plus1 a₀ c₀ d₀ ha₀ hc₀ hd₀ (by omega)
  · exact .minus2_plus1_plus1 a₀ c₀ ha₀ hc₀ (by omega)
  · exact .minus2_plus1_plus1 a₀ d₀ ha₀ hd₀ (by omega)
  · exact .minus3_plus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (pair (.together s b₀ c₀ s hs hb₀ hc₀ hs (by omega)))
  · exact False.elim (pair (.together s b₀ s d₀ hs hb₀ hs hd₀ (by omega)))
  · exact .minus1_plus1_plus1 s b₀ s hs hb₀ hs (by omega)
  · exact False.elim (pair (.together s s c₀ d₀ hs hs hc₀ hd₀ (by omega)))
  · exact .minus1_plus1_plus1 s c₀ s hs hc₀ hs (by omega)
  · exact .minus1_plus1_plus1 s d₀ s hs hd₀ hs (by omega)
  · exact .minus2_plus1_plus1 s s hs hs (by omega)

private theorem lift_unit {A : Nat → Prop} (s x y z a b c d : Nat) (hs : A s)
    (_xy : x<y) (yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b) (hc : c=x ∨ A c) (hd : d=x ∨ A d)
    (eq : y+a+b=z+c+d) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  obtain ⟨id,d₀,hd₀,rfl⟩ := encode s x d hs hd
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  have ld := below d₀ hd₀
  cases ia <;> cases ib <;> cases ic <;> cases id <;> simp only [choose] at eq
  · exact False.elim (pair (.unit a₀ b₀ c₀ d₀ ha₀ hb₀ hc₀ hd₀ (by omega)))
  · exact .plus1_minus1_plus1 c₀ a₀ b₀ hc₀ ha₀ hb₀ (by omega)
  · exact .plus1_minus1_plus1 d₀ a₀ b₀ hd₀ ha₀ hb₀ (by omega)
  · omega
  · exact .minus1_minus1_plus1 c₀ d₀ a₀ hc₀ hd₀ ha₀ (by omega)
  · exact False.elim (pair (.unit a₀ s c₀ s ha₀ hs hc₀ hs (by omega)))
  · exact False.elim (pair (.unit a₀ s s d₀ ha₀ hs hs hd₀ (by omega)))
  · exact .plus1_minus1_plus1 s a₀ s hs ha₀ hs (by omega)
  · exact .minus1_minus1_plus1 c₀ d₀ b₀ hc₀ hd₀ hb₀ (by omega)
  · exact False.elim (pair (.unit s b₀ c₀ s hs hb₀ hc₀ hs (by omega)))
  · exact False.elim (pair (.unit s b₀ s d₀ hs hb₀ hs hd₀ (by omega)))
  · exact .plus1_minus1_plus1 s b₀ s hs hb₀ hs (by omega)
  · exact .minus2_minus1_plus1 c₀ d₀ hc₀ hd₀ (by omega)
  · exact .minus1_minus1_plus1 c₀ s s hc₀ hs hs (by omega)
  · exact .minus1_minus1_plus1 d₀ s s hd₀ hs hs (by omega)
  · exact False.elim (pair (.unit s s s s hs hs hs hs (by omega)))

private theorem lift_twoOne {A : Nat → Prop} (s x y z a b c : Nat) (hs : A s)
    (_xy : x<y) (_yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b) (hc : c=x ∨ A c)
    (eq : y+y+c=z+a+b) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  cases ia <;> cases ib <;> cases ic <;> simp only [choose] at eq
  · exact False.elim (pair (.twoOne a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)))
  · exact .minus1_minus2_plus1 a₀ b₀ ha₀ hb₀ (by omega)
  · exact .plus1_minus2_plus1 a₀ c₀ ha₀ hc₀ (by omega)
  · exact False.elim (pair (.twoOne a₀ s s ha₀ hs hs (by omega)))
  · exact .plus1_minus2_plus1 b₀ c₀ hb₀ hc₀ (by omega)
  · exact False.elim (pair (.twoOne s b₀ s hs hb₀ hs (by omega)))
  · exact .plus2_minus2_plus1 c₀ hc₀ (by omega)
  · exact .plus1_minus2_plus1 s s hs hs (by omega)

private theorem lift_threeOne {A : Nat → Prop} (s x y z a b : Nat) (hs : A s)
    (_xy : x<y) (_yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b)
    (eq : y+y+y=z+a+b) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (pair (.threeOne a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .plus1_minus3_plus1 a₀ ha₀ (by omega)
  · exact .plus1_minus3_plus1 b₀ hb₀ (by omega)
  · exact .plus2_minus3_plus1 (by omega)

private theorem lift_oneTwo {A : Nat → Prop} (s x y z a b c : Nat) (hs : A s)
    (xy : x<y) (yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b) (hc : c=x ∨ A c)
    (eq : y+a+b=z+z+c) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  cases ia <;> cases ib <;> cases ic <;> simp only [choose] at eq
  · exact False.elim (pair (.oneTwo a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)))
  · omega
  · exact .minus1_minus1_plus2 c₀ a₀ hc₀ ha₀ (by omega)
  · exact False.elim (pair (.oneTwo a₀ s s ha₀ hs hs (by omega)))
  · exact .minus1_minus1_plus2 c₀ b₀ hc₀ hb₀ (by omega)
  · exact False.elim (pair (.oneTwo s b₀ s hs hb₀ hs (by omega)))
  · exact .minus2_minus1_plus2 c₀ hc₀ (by omega)
  · exact .minus1_minus1_plus2 s s hs hs (by omega)

private theorem lift_twoTwo {A : Nat → Prop} (s x y z a b : Nat) (hs : A s)
    (_xy : x<y) (yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a) (hb : b=x ∨ A b)
    (eq : y+y+a=z+z+b) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (pair (.twoTwo a₀ b₀ ha₀ hb₀ (by omega)))
  · omega
  · exact .minus1_minus2_plus2 b₀ hb₀ (by omega)
  · exact False.elim (pair (.twoTwo s s hs hs (by omega)))

private theorem lift_threeTwo {A : Nat → Prop} (s x y z a : Nat) (hs : A s)
    (_xy : x<y) (_yz : y<z) (below : ∀a,A a → a<x)
    (pair : ¬SevenPairObstructions.Obstruction A y z)
    (ha : a=x ∨ A a)
    (eq : y+y+y=z+z+a) :
    ThreeSiteObstructions.Obstruction A x y z := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (pair (.threeTwo a₀ ha₀ (by omega)))
  · exact .plus1_minus3_plus2 (by omega)

/-- Exact three-site extension criterion. The three pairwise subextensions
are assumed B3. All variables on the tests' old sides range over the
original prefix, before any of x,y,z is inserted. -/
theorem iff_no_obstruction (row : List Nat) (s x y z : Nat) (hs : s∈row)
    (below : ∀a∈row,a<x) (xy : x<y) (yz : y<z)
    (pairXY : B3 (fun a => a∈y::x::row))
    (pairXZ : B3 (fun a => a∈z::x::row))
    (pairYZ : B3 (fun a => a∈z::y::row)) :
    B3 (fun a => a∈z::y::x::row) ↔ ¬ThreeSiteObstructions.Obstruction (fun a => a∈row) x y z := by
  constructor
  · intro full ob
    apply ThreeSiteObstructions.excludes full _ _ (Nat.ne_of_gt ((Nat.lt_trans xy yz)))
      (Nat.ne_of_gt yz) _ _ _ ob
    · intro a ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    · intro a ha
      exact Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans xy yz))))
    · simp
    · simp
    · simp
  · intro clean
    have older : ∀a∈x::row,a<y := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact xy
      · exact (Nat.lt_trans (below a ha) xy)
    have pair : ¬SevenPairObstructions.Obstruction (fun a => a∈row) y z :=
      SevenPairObstructions.excludes pairYZ (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) xy))) (Nat.ne_of_lt yz) (by simp) (by simp)
    apply (SevenPairClassification.iff_no_obstruction (x::row) x y z (by simp) older yz pairXY pairXZ).mpr
    intro ob
    apply clean
    cases ob with
    | together a b c d ha hb hc hd eq =>
      exact lift_together s x y z a b c d hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) (List.mem_cons.mp hd) eq
    | unit a b c d ha hb hc hd eq =>
      exact lift_unit s x y z a b c d hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) (List.mem_cons.mp hd) eq
    | twoOne a b c ha hb hc eq =>
      exact lift_twoOne s x y z a b c hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) eq
    | threeOne a b ha hb eq =>
      exact lift_threeOne s x y z a b hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | oneTwo a b c ha hb hc eq =>
      exact lift_oneTwo s x y z a b c hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) eq
    | twoTwo a b ha hb eq =>
      exact lift_twoTwo s x y z a b hs xy yz below pair
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | threeTwo a ha eq =>
      exact lift_threeTwo s x y z a hs xy yz below pair
        (List.mem_cons.mp ha) eq

end Erdos41.ThreeSiteClassification
#print axioms Erdos41.ThreeSiteClassification.iff_no_obstruction
