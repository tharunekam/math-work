import FleetHelpers.DualCertificate

namespace FleetHelpers.PackedLinear

open FleetHelpers.DualCertificate

/-- Evaluation of an integer coefficient list in increasing powers of the base. -/
def encode (base : Nat) : List Int → Int
  | [] => 0
  | a :: t => a + (base : Int) * encode base t

def norm : List Int → Nat
  | [] => 0
  | a :: t => a.natAbs + norm t

theorem encode_plus (base : Nat) (a b : List Int) :
    encode base (plus a b) = encode base a + encode base b := by
  induction a generalizing b with
  | nil => simp [plus,encode]
  | cons a t ih =>
    cases b with
    | nil => simp [plus,encode]
    | cons b u =>
      simp only [plus,encode,ih,Int.mul_add]
      omega

theorem encode_scale (base k : Nat) (a : List Int) :
    encode base (a.map (fun x => (k : Int) * x)) = (k : Int) * encode base a := by
  induction a with
  | nil => simp [encode]
  | cons x t ih =>
    simp only [List.map_cons,encode,ih,Int.mul_add]
    rw [Int.mul_left_comm (base : Int) (k : Int)]

theorem norm_plus (a b : List Int) : norm (plus a b) ≤ norm a + norm b := by
  induction a generalizing b with
  | nil => simp [plus,norm]
  | cons a t ih =>
    cases b with
    | nil => simp [plus,norm]
    | cons b u =>
      have head := Int.natAbs_add_le a b
      have tail := ih u
      simp only [plus,norm]
      omega

theorem norm_scale (k : Nat) (a : List Int) :
    norm (a.map (fun x => (k : Int) * x)) = k * norm a := by
  induction a with
  | nil => simp [norm]
  | cons x t ih =>
    simp only [List.map_cons,norm,Int.natAbs_mul,Int.natAbs_natCast,ih,Nat.mul_add]

/-- Within the certified absolute-sum bound, a zero polynomial value detects
every individual zero coefficient of the linear combination. -/
theorem zeroes_of_encoded (base : Nat) (a : List Int)
    (small : norm a < base) (h : encode base a = 0) : zeroes a = true := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    change x.natAbs + norm t < base at small
    change x + (base : Int) * encode base t = 0 at h
    have dvd : (base : Int) ∣ x := by
      refine ⟨-encode base t,?_⟩
      rw [Int.mul_neg]
      omega
    have hx : x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
      (by rw [Int.natAbs_natCast]; omega)
    have product : (base : Int) * encode base t = 0 := by omega
    have nz : (base : Int) ≠ 0 := by omega
    have tail := (Int.mul_eq_zero.mp product).resolve_left nz
    simp [zeroes,hx,ih (by omega) tail]

end FleetHelpers.PackedLinear
