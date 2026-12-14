namespace W32OrientedCoset

theorem nonzero_left_factor_decode {R : Type*} [CommRing R] [IsDomain R]
    {u v w : R} (hu : u ≠ 0) (he : u*v=u*w) : v=w := by
  have hz : u*(v-w)=0 := by rw [mul_sub, he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

theorem split_norm_factor {R : Type*} [CommRing R] (r x y : R)
    (hr : r^2+r+1=0) :
    (x+y*r)*(x+y*(-1-r))=x^2-x*y+y^2 := by
  linear_combination (-y^2) * hr

theorem split_collision_coordinate_decode {F : Type*} [Field F]
    (r x y x' y' : F) (hr : r^2+r+1=0) (hsep : 2*r+1 ≠ 0)
    (h₁ : x+y*r=x'+y'*r) (hnz : x+y*r ≠ 0)
    (hN : x^2-x*y+y^2=x'^2-x'*y'+y'^2) : x=x' ∧ y=y' := by
  have hp : (x+y*r)*(x+y*(-1-r))=(x+y*r)*(x'+y'*(-1-r)) := by
    calc
      _ = x^2-x*y+y^2 := split_norm_factor r x y hr
      _ = x'^2-x'*y'+y'^2 := hN
      _ = (x'+y'*r)*(x'+y'*(-1-r)) := (split_norm_factor r x' y' hr).symm
      _ = _ := by rw [← h₁]
  have h₂ : x+y*(-1-r)=x'+y'*(-1-r) := nonzero_left_factor_decode hnz hp
  have hm : (2*r+1)*(y-y')=0 := by linear_combination h₁ - h₂
  have hy : y=y' := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hsep)
  rw [hy] at h₁
  exact ⟨add_right_cancel h₁, hy⟩

theorem rational_chord_sq_dvd (p x y : ℤ) (hx : p ∣ x) (hy : p ∣ y) :
    p^2 ∣ x^2-x*y+y^2 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u^2-u*v+v^2, ?_⟩
  rw [hu,hv]
  ring

def eNorm (z : ℤ × ℤ) : ℤ := z.1^2-z.1*z.2+z.2^2

def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1-z.2*w.2)

theorem eNorm_eMul (z w : ℤ × ℤ) : eNorm (eMul z w)=eNorm z*eNorm w := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  exact W32RowColumn.eisenstein_norm_product x y u v

theorem combined_chord_norm_dvd (h g w : ℤ × ℤ) (P Q : ℤ)
    (hP : eNorm h=P) (hQ : eNorm g=Q) :
    P*Q ∣ eNorm (eMul (eMul h g) w) := by
  refine ⟨eNorm w, ?_⟩
  rw [eNorm_eMul,eNorm_eMul,hP,hQ]

theorem norm_box_capacity (x y a b c : ℤ)
    (hx : x^2 ≤ a^2) (hy : y^2 ≤ b^2) (hxy : (x-y)^2 ≤ c^2) :
    2*(x^2-x*y+y^2) ≤ a^2+b^2+c^2 := by
  calc
    _ = x^2+y^2+(x-y)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add hx hy) hxy

theorem short_oriented_chord (P Q x y : ℤ) (hP : 0<P) (hQ : 0<Q)
    (hd : P*Q ∣ x^2-x*y+y^2) (hs : x^2-x*y+y^2<P*Q) :
    x=0 ∧ y=0 :=
  W32RowColumn.short_common_chord (P*Q) x y (mul_pos hP hQ) hd hs

theorem heavy_classes_obstruction {α β R : Type*}
    (f : α → R) (g : β → R) (ma : α → ℕ) (mb : β → ℕ) (K : ℕ)
    (h : ∀ a b, f a ≠ g b → ma a ≤ K ∧ mb b ≤ K)
    (hp : ∃ a b, f a ≠ g b) :
    (∀ a, ma a ≤ K) ∨ (∀ b, mb b ≤ K) := by
  classical
  by_cases hA : ∀ a, ma a ≤ K
  · exact Or.inl hA
  · right
    push_neg at hA
    obtain ⟨a, ha⟩ := hA
    intro b
    by_contra hb
    obtain ⟨x,y,hxy⟩ := hp
    have heA : ∀ v, f a=g v := by
      intro v
      by_contra hne
      exact (not_le_of_gt ha) (h a v hne).1
    have heB : ∀ u, f u=g b := by
      intro u
      by_contra hne
      exact hb (h u b hne).2
    exact hxy ((heB x).trans ((heA b).symm.trans (heA y)))

end W32OrientedCoset

namespace W32OrientedCosetWitness

def A0 : Finset (ℤ × ℤ) := {(-87,-478),(-538,-410),(432,-27),(-19,41),(-470,109),(500,492),(49,560)}
def A1 : Finset (ℤ × ℤ) := {(-219,-630),(-670,-562),(300,-179),(-151,-111),(-602,-43),(368,340),(-83,408)}
def B0 : Finset (ℤ × ℤ) := {(130,-380),(-321,-312),(649,71),(198,139),(-253,207),(717,590),(266,658)}
def B1 : Finset (ℤ × ℤ) := {(-46,-561),(-497,-493),(473,-110),(22,-42),(-429,26),(541,409),(90,477)}
def A : Finset (ℤ × ℤ) := A0 ∪ A1
def B : Finset (ℤ × ℤ) := B0 ∪ B1
def diff (a b : ℤ × ℤ) : ℤ × ℤ := (b.1-a.1,b.2-a.2)
def sq (a b : ℤ × ℤ) : ℤ := W32OrientedCoset.eNorm (diff a b)
def vectors (U V : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (U ×ˢ V).image (fun ab => diff ab.1 ab.2)
def labels (U V : Finset (ℤ × ℤ)) : Finset ℤ :=
  (U ×ˢ V).image (fun ab => sq ab.1 ab.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_palette : A.card=14 ∧ B.card=14 ∧ Disjoint A B ∧ (labels A B).card=76 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_coset_norm_injections :
    (vectors A0 B0).card=19 ∧ (labels A0 B0).card=19 ∧
    (vectors A0 B1).card=19 ∧ (labels A0 B1).card=19 ∧
    (vectors A1 B0).card=19 ∧ (labels A1 B0).card=19 ∧
    (vectors A1 B1).card=19 ∧ (labels A1 B1).card=19 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pair_cover :
    (∀ ab ∈ A0 ×ˢ B0, sq ab.1 ab.2 % 7=0) ∧
    (∀ ab ∈ A0 ×ˢ B1, sq ab.1 ab.2 % 13=0) ∧
    (∀ ab ∈ A1 ×ˢ B0, sq ab.1 ab.2 % 43=0) ∧
    (∀ ab ∈ A1 ×ˢ B1, sq ab.1 ab.2 % 61=0) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem primitive :
    (11973:ℤ) ∈ labels A B ∧ (22753:ℤ) ∈ labels A B ∧ Nat.gcd 11973 22753=1 := by decide

end W32OrientedCosetWitness
