import Init

/-! Combine local integer coordinates by the Chinese remainder theorem, then
choose a representative in a prescribed horizontal interval. Each insertion
supplies Bézout coefficients for the running modulus and the new modulus. -/

namespace SunPrimitiveCrtCoordinates

structure Residue where
  modulus : Int
  x : Int
  y : Int

def Fits (r : Residue) (x y : Int) : Prop :=
  r.modulus ∣ x - r.x ∧ r.modulus ∣ y - r.y

/-- The modulus index is exactly the product of the moduli inserted so far. -/
inductive CoprimeSystem : Int → List Residue → Prop where
  | nil : CoprimeSystem 1 []
  | add (M : Int) (rows : List Residue) (r : Residue) (u v : Int)
      (prev : CoprimeSystem M rows) (pos : 0 < r.modulus)
      (bezout : M*u + r.modulus*v = 1) :
      CoprimeSystem (M*r.modulus) (r :: rows)


/-- Euclid's algorithm supplies the coefficients for natural-number moduli. -/
theorem bezout_nat (m n : Nat) :
    ∃ u v : Int, (m : Int)*u + (n : Int)*v = (m.gcd n : Int) := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨0, 1, by simp⟩
    · obtain ⟨u, v, hv⟩ := ih (n%m) (Nat.mod_lt n (by omega)) m
      have div : (↑(n%m) : Int) + (m : Int)*↑(n/m) = (n : Int) := by
        simpa only [Int.natCast_add, Int.natCast_mul] using
          congrArg (fun t : Nat => (t : Int)) (Nat.mod_add_div n m)
      have diff : (n : Int) - (m : Int)*↑(n/m) = (↑(n%m) : Int) := by omega
      refine ⟨v - ↑(n/m)*u, u, ?_⟩
      rw [Nat.gcd_rec m n]
      calc
        _ = ((n : Int) - (m : Int)*↑(n/m))*u + (m : Int)*v := by grind
        _ = _ := by rw [diff]; exact hv

/-- A positive natural modulus can be inserted from the gcd test alone. -/
theorem add_coprime (M m : Nat) (rows : List Residue) (a b : Int)
    (prev : CoprimeSystem (M : Int) rows) (hm : 0 < m) (hc : M.gcd m = 1) :
    CoprimeSystem ((M : Int)*(m : Int)) (⟨m, a, b⟩ :: rows) := by
  obtain ⟨u, v, hu⟩ := bezout_nat M m
  apply CoprimeSystem.add (M : Int) rows ⟨m, a, b⟩ u v prev
  · show 0 < (m : Int)
    omega
  · simpa only [hc, Int.natCast_one] using hu

/-- Merge two residue classes by an explicit integer formula. -/
theorem merge_coordinate (M m u v a b : Int) (bezout : M*u + m*v = 1) :
    M ∣ (a + M*u*(b-a)) - a ∧ m ∣ (a + M*u*(b-a)) - b := by
  constructor
  · exact ⟨u*(b-a), by grind⟩
  · have eq : (a + M*u*(b-a)) - b = (M*u-1)*(b-a) := by grind
    have unit : M*u-1 = -(m*v) := by omega
    exact ⟨v*(a-b), by rw [eq, unit]; grind⟩

private theorem transport {m M a b c : Int}
    (hm : m ∣ M) (hb : m ∣ b-a) (hc : M ∣ c-b) : m ∣ c-a := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨e, he⟩ := hb
  obtain ⟨f, hf⟩ := hc
  rw [hd] at hf
  exact ⟨e+d*f, by grind⟩

/-- A finite sequence of merges gives simultaneous local coordinates. -/
theorem coordinate_classes {M : Int} {rows : List Residue}
    (h : CoprimeSystem M rows) :
    0 < M ∧ (∀ r ∈ rows, r.modulus ∣ M) ∧
      ∃ a b : Int, ∀ r ∈ rows, Fits r a b := by
  induction h with
  | nil => exact ⟨by decide, by simp, 0, 0, by simp⟩
  | add M rows r u v _ pos bezout ih =>
    obtain ⟨hM, hdiv, a, b, hab⟩ := ih
    obtain ⟨hxM, hxr⟩ := merge_coordinate M r.modulus u v a r.x bezout
    obtain ⟨hyM, hyr⟩ := merge_coordinate M r.modulus u v b r.y bezout
    refine ⟨Int.mul_pos hM pos, ?_, a + M*u*(r.x-a), b + M*u*(r.y-b), ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with eq | hs
      · subst s
        exact ⟨M, Int.mul_comm _ _⟩
      · obtain ⟨d, hd⟩ := hdiv s hs
        exact ⟨d*r.modulus, by rw [hd]; exact Int.mul_assoc _ _ _⟩
    · intro s hs
      rcases List.mem_cons.mp hs with eq | hs
      · subst s
        exact ⟨hxr, hyr⟩
      · obtain ⟨hx, hy⟩ := hab s hs
        exact ⟨transport (hdiv s hs) hx hxM, transport (hdiv s hs) hy hyM⟩

/-- This specific representative, B + (a-B) % M, lies in [B,B+M). -/
theorem in_interval (a B M : Int) (pos : 0 < M) :
    B ≤ B + (a-B)%M ∧ B + (a-B)%M < B+M ∧ M ∣ (B + (a-B)%M) - a := by
  have nonneg := Int.emod_nonneg (a-B) (by omega : M ≠ 0)
  have lt := Int.emod_lt_of_pos (a-B) pos
  have div := Int.emod_add_mul_ediv (a-B) M
  exact ⟨by omega, by omega, -((a-B)/M), by grind⟩

/-- Choose x in [B,B+M) and y in [0,M), simultaneously satisfying every
local pair. The lower edge B may be any integer. -/
theorem bounded_coordinates {M : Int} {rows : List Residue}
    (h : CoprimeSystem M rows) (B : Int) :
    ∃ x y : Int, B ≤ x ∧ x < B+M ∧ 0 ≤ y ∧ y < M ∧
      ∀ r ∈ rows, Fits r x y := by
  obtain ⟨hM, hdiv, a, b, hab⟩ := coordinate_classes h
  obtain ⟨hx0, hx1, hx⟩ := in_interval a B M hM
  obtain ⟨hy0, hy1, hy⟩ := in_interval b 0 M hM
  refine ⟨B + (a-B)%M, 0 + (b-0)%M, hx0, hx1, hy0, by simpa using hy1, ?_⟩
  intro r hr
  obtain ⟨ha, hb⟩ := hab r hr
  exact ⟨transport (hdiv r hr) ha hx, transport (hdiv r hr) hb hy⟩


/-- Natural-number form for the downstream shell bound. The residue data may
still be signed, as in the local norm-lifting theorem. -/
theorem bounded_naturals {M : Nat} {rows : List Residue}
    (h : CoprimeSystem (M : Int) rows) (B : Nat) :
    ∃ x y : Nat, B ≤ x ∧ x < B+M ∧ y < M ∧ ∀ r ∈ rows, Fits r x y := by
  obtain ⟨x, y, hx0, hx1, hy0, hy1, hxy⟩ := bounded_coordinates h (B : Int)
  have xcast : (x.toNat : Int) = x := by omega
  have ycast : (y.toNat : Int) = y := by omega
  refine ⟨x.toNat, y.toNat, by omega, by omega, by omega, ?_⟩
  intro r hr
  simpa only [xcast, ycast] using hxy r hr

/-- A local condition on the squared norm survives the coordinate merges. -/
theorem norm_preserved {r : Residue} {x y t : Int}
    (h : Fits r x y) (ht : r.modulus ∣ t - (r.x^2 + r.y^2)) :
    r.modulus ∣ t - (x^2 + y^2) := by
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := h
  obtain ⟨f, hf⟩ := ht
  refine ⟨f - d*(x+r.x) - e*(y+r.y), ?_⟩
  have hx : x^2 - r.x^2 = r.modulus*d*(x+r.x) := by rw [← hd]; grind
  have hy : y^2 - r.y^2 = r.modulus*e*(y+r.y) := by rw [← he]; grind
  grind

end SunPrimitiveCrtCoordinates

#print axioms SunPrimitiveCrtCoordinates.bezout_nat
#print axioms SunPrimitiveCrtCoordinates.add_coprime
#print axioms SunPrimitiveCrtCoordinates.merge_coordinate
#print axioms SunPrimitiveCrtCoordinates.coordinate_classes
#print axioms SunPrimitiveCrtCoordinates.in_interval
#print axioms SunPrimitiveCrtCoordinates.bounded_coordinates
#print axioms SunPrimitiveCrtCoordinates.bounded_naturals
#print axioms SunPrimitiveCrtCoordinates.norm_preserved
