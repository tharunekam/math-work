import RamifiedLeadingNorm

namespace Erdos132.RamifiedGradeBlocks

open RamifiedLeadingNorm
variable {R F : Type*} [CommRing R] [Field F]

def Divisible (pi : R) (k : ℕ) (x : R) : Prop :=
  ∃ z : R, x=pi^k*z

def Prefix (pi : R) (k : ℕ) (x : R) : Set R :=
  {z | Divisible pi k (x-z)}

theorem zero_divisible (pi : R) (k : ℕ) : Divisible pi k 0 :=
  ⟨0,by simp⟩

theorem lower (pi : R) {k l : ℕ} {x : R} (le : k≤l)
    (h : Divisible pi l x) : Divisible pi k x := by
  obtain ⟨z,hz⟩ := h
  refine ⟨pi^(l-k)*z,?_⟩
  calc
    x=pi^l*z := hz
    _=pi^(k+(l-k))*z := by rw [Nat.add_sub_of_le le]
    _=_ := by rw [pow_add]; ring

private theorem self_mem (pi : R) (k : ℕ) (x : R) : x ∈ Prefix pi k x := by
  change Divisible pi k (x-x)
  rw [sub_self]
  exact zero_divisible pi k

/-- Principal congruence classes are modeled as sets, avoiding a choice
of a quotient-ring API or any assumption about ideal factorization. -/
theorem prefix_iff (pi : R) (k : ℕ) (x y : R) :
    Prefix pi k x=Prefix pi k y ↔ Divisible pi k (x-y) := by
  constructor
  · intro eq
    have h := self_mem pi k y
    rw [←eq] at h
    exact h
  · rintro ⟨a,ha⟩
    ext z
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨b-a,?_⟩
      calc
        y-z=(x-z)-(x-y) := by ring
        _=pi^k*(b-a) := by rw [hb,ha]; ring
    · rintro ⟨b,hb⟩
      refine ⟨a+b,?_⟩
      calc
        x-z=(x-y)+(y-z) := by ring
        _=pi^k*(a+b) := by rw [ha,hb]; ring

noncomputable def representative (S : Set R) : R := by
  classical
  exact if h : S.Nonempty then Classical.choose h else 0

private theorem representative_mem {S : Set R} (h : S.Nonempty) :
    representative S ∈ S := by
  classical
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem prefix_nonempty (pi : R) (k : ℕ) (x : R) :
    (Prefix pi k x).Nonempty := ⟨x,self_mem pi k x⟩

noncomputable def coefficient (pi : R) (k : ℕ) (x : R) : R :=
  Classical.choose (representative_mem (prefix_nonempty pi k x))

private theorem coefficient_spec (pi : R) (k : ℕ) (x : R) :
    x-representative (Prefix pi k x)=pi^k*coefficient pi k x :=
  Classical.choose_spec (representative_mem (prefix_nonempty pi k x))

noncomputable def digit (rho : R →+* F) (pi : R) (k : ℕ) (x : R) : F :=
  rho (coefficient pi k x)

private theorem difference (pi : R) (k : ℕ) (x y : R)
    (eq : Prefix pi k x=Prefix pi k y) :
    x-y=pi^k*(coefficient pi k x-coefficient pi k y) := by
  have same := congrArg representative eq
  calc
    x-y=(x-representative (Prefix pi k x))-(y-representative (Prefix pi k y)) := by
      rw [same]
      ring
    _=_ := by rw [coefficient_spec,coefficient_spec]; ring

/-- A first nonzero digit is exactly a difference of the digits within
the corresponding prefix. The statement also holds for the zero digit. -/
theorem leading_digit_iff [IsDomain R] (rho : R →+* F) (pi : R)
    (pn : pi≠0) (k : ℕ) (x y : R) (d : F) :
    Leading rho pi (x-y) k d ↔
      Prefix pi k x=Prefix pi k y ∧ digit rho pi k x-digit rho pi k y=d := by
  constructor
  · rintro ⟨z,hz,rz⟩
    have eq := (prefix_iff pi k x y).mpr ⟨z,hz⟩
    have same := mul_left_cancel₀ (pow_ne_zero k pn)
      ((difference pi k x y eq).symm.trans hz)
    refine ⟨eq,?_⟩
    unfold digit
    rw [←map_sub,same,rz]
  · rintro ⟨eq,hd⟩
    refine ⟨coefficient pi k x-coefficient pi k y,difference pi k x y eq,?_⟩
    simpa only [digit,map_sub] using hd

/-- e=2h+1. The non-leading coordinate only needs a lower divisibility
bound, rather than an actual leading term. This handles zero coordinates. -/
def EvenWitness (rho : R →+* F) (pi : R) (h a : ℕ) (d : F)
    (u v : R) : Prop :=
  Leading rho pi u a d ∧ Divisible pi (a-h) v

def OddWitness (rho : R →+* F) (pi : R) (h b : ℕ) (d : F)
    (u v : R) : Prop :=
  Divisible pi (h+b+1) u ∧ Leading rho pi v b d

theorem even_sound (rho : R →+* F) (pi unit : R) (h a : ℕ) (d : F)
    (u v : R) (pz : rho pi=0) (ram : (2:R)=pi^(2*h+1)*unit)
    (w : EvenWitness rho pi h a d u v) :
    Leading rho pi (Q u v) (2*a) (d^2) := by
  rcases w with ⟨⟨x,hx,rx⟩,⟨y,hy⟩⟩
  rw [hx,hy]
  have res := even_leading rho pi unit x y (2*h+1) a (a-h) pz ram (by omega)
  simpa only [rx] using res

theorem odd_sound (rho : R →+* F) (pi unit : R) (h b : ℕ) (d : F)
    (u v : R) (pz : rho pi=0) (ram : (2:R)=pi^(2*h+1)*unit)
    (w : OddWitness rho pi h b d u v) :
    Leading rho pi (Q u v) (2*h+1+2*b) (rho unit*d^2) := by
  rcases w with ⟨⟨x,hx⟩,⟨y,hy,ry⟩⟩
  rw [hx,hy]
  have res := odd_leading rho pi unit x y (2*h+1) (h+b+1) b pz ram (by omega)
  simpa only [ry] using res

private theorem lead_divisible (rho : R →+* F) (pi : R)
    {x : R} {k : ℕ} {d : F} (h : Leading rho pi x k d) :
    Divisible pi k x := by
  obtain ⟨z,hz,_⟩ := h
  exact ⟨z,hz⟩

/-- Only the ordinary DVR leading-factor property is required. No
completeness, finiteness of the residue field or choice of uniformizer
normalization is required. -/
def LeadingComplete (rho : R →+* F) (pi : R) : Prop :=
  ∀ x : R, x≠0 → ∃ k : ℕ, ∃ d : F, d≠0 ∧ Leading rho pi x k d

theorem witness_exists (rho : R →+* F) (pi : R) (h : ℕ) (u v : R)
    (complete : LeadingComplete rho pi) (ne : u≠0 ∨ v≠0) :
    (∃ a d, d≠0 ∧ EvenWitness rho pi h a d u v) ∨
      (∃ b d, d≠0 ∧ OddWitness rho pi h b d u v) := by
  by_cases hu : u=0
  · subst u
    have hv : v≠0 := by
      rcases ne with hn|hn
      · exact False.elim (hn rfl)
      · exact hn
    obtain ⟨b,d,dn,hb⟩ := complete v hv
    exact Or.inr ⟨b,d,dn,zero_divisible pi _,hb⟩
  · by_cases hv : v=0
    · subst v
      obtain ⟨a,d,dn,ha⟩ := complete u hu
      exact Or.inl ⟨a,d,dn,ha,zero_divisible pi _⟩
    · obtain ⟨a,d,dn,ha⟩ := complete u hu
      obtain ⟨b,f,fn,hb⟩ := complete v hv
      by_cases order : a≤h+b
      · exact Or.inl ⟨a,d,dn,ha,lower pi (by omega : a-h≤b)
          (lead_divisible rho pi hb)⟩
      · exact Or.inr ⟨b,f,fn,lower pi (by omega : h+b+1≤a)
          (lead_divisible rho pi ha),hb⟩

/-- The two norm grades are exact: no other geometry can share a grade. -/
theorem even_iff [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit : R) (h a : ℕ) (d : F) (u v : R)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (ne : u≠0 ∨ v≠0) (dn : d≠0) :
    Leading rho pi (Q u v) (2*a) (d^2) ↔ EvenWitness rho pi h a d u v := by
  constructor
  · intro lead
    rcases witness_exists rho pi h u v complete ne with ⟨b,f,fn,w⟩|⟨b,f,fn,w⟩
    · obtain ⟨eq,ef⟩ := equal_even rho pi (Q u v) pn pz dn fn lead
        (even_sound rho pi unit h b f u v pz ram w)
      simpa only [←eq,←ef] using w
    · exact False.elim (parity_disjoint rho pi (Q u v) pn pz
        (by omega : (2*h+1)%2=1) (pow_ne_zero 2 dn)
        (mul_ne_zero cn (pow_ne_zero 2 fn)) lead
        (odd_sound rho pi unit h b f u v pz ram w))
  · exact even_sound rho pi unit h a d u v pz ram

theorem odd_iff [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit : R) (h b : ℕ) (d : F) (u v : R)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (ne : u≠0 ∨ v≠0) (dn : d≠0) :
    Leading rho pi (Q u v) (2*h+1+2*b) (rho unit*d^2) ↔
      OddWitness rho pi h b d u v := by
  constructor
  · intro lead
    rcases witness_exists rho pi h u v complete ne with ⟨a,f,fn,w⟩|⟨a,f,fn,w⟩
    · exact False.elim (parity_disjoint rho pi (Q u v) pn pz
        (by omega : (2*h+1)%2=1) (pow_ne_zero 2 fn)
        (mul_ne_zero cn (pow_ne_zero 2 dn))
        (even_sound rho pi unit h a f u v pz ram w) lead)
    · obtain ⟨eq,ef⟩ := equal_odd rho pi (Q u v) pn pz (2*h+1) cn dn fn lead
        (odd_sound rho pi unit h a f u v pz ram w)
      simpa only [←eq,←ef] using w
  · exact odd_sound rho pi unit h b d u v pz ram

/-- Exact block key and next digit for an even grade. -/
theorem even_block [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit : R) (h a : ℕ) (d : F) (u1 u2 v1 v2 : R)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (ne : u1-u2≠0 ∨ v1-v2≠0) (dn : d≠0) :
    Leading rho pi (Q (u1-u2) (v1-v2)) (2*a) (d^2) ↔
      Prefix pi a u1=Prefix pi a u2 ∧
      Prefix pi (a-h) v1=Prefix pi (a-h) v2 ∧
      digit rho pi a u1-digit rho pi a u2=d := by
  rw [even_iff rho pi unit h a d (u1-u2) (v1-v2) pn pz cn ram complete ne dn]
  unfold EvenWitness
  rw [leading_digit_iff rho pi pn a u1 u2 d,←prefix_iff pi (a-h) v1 v2]
  tauto

/-- Exact block key and next digit for an odd grade. -/
theorem odd_block [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit : R) (h b : ℕ) (d : F) (u1 u2 v1 v2 : R)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (ne : u1-u2≠0 ∨ v1-v2≠0) (dn : d≠0) :
    Leading rho pi (Q (u1-u2) (v1-v2)) (2*h+1+2*b) (rho unit*d^2) ↔
      Prefix pi (h+b+1) u1=Prefix pi (h+b+1) u2 ∧
      Prefix pi b v1=Prefix pi b v2 ∧
      digit rho pi b v1-digit rho pi b v2=d := by
  rw [odd_iff rho pi unit h b d (u1-u2) (v1-v2) pn pz cn ram complete ne dn]
  unfold OddWitness
  rw [←prefix_iff pi (h+b+1) u1 u2,leading_digit_iff rho pi pn b v1 v2 d] <;> tauto

end Erdos132.RamifiedGradeBlocks

#print axioms Erdos132.RamifiedGradeBlocks.zero_divisible
#print axioms Erdos132.RamifiedGradeBlocks.lower
#print axioms Erdos132.RamifiedGradeBlocks.prefix_iff
#print axioms Erdos132.RamifiedGradeBlocks.leading_digit_iff
#print axioms Erdos132.RamifiedGradeBlocks.even_sound
#print axioms Erdos132.RamifiedGradeBlocks.odd_sound
#print axioms Erdos132.RamifiedGradeBlocks.witness_exists
#print axioms Erdos132.RamifiedGradeBlocks.even_iff
#print axioms Erdos132.RamifiedGradeBlocks.odd_iff
#print axioms Erdos132.RamifiedGradeBlocks.even_block
#print axioms Erdos132.RamifiedGradeBlocks.odd_block
