import W51WallGrid

/-! A finite certificate for all four-low-bit row groups. The 114
nonempty masks reachable from individual digits, together with the
empty mask, are closed under all four possible high contexts. Each
one-step sum of child weights is at most 21/16 of its parent weight.
The verification includes the transitions and the weight inequalities. -/
namespace W51.WallGridCertificate

open W51.WallGrid W51.ForcedPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def group0 : List Nat := [0,1,2,3,4,7,8,11,12,13,14,15]
private def group1 : List Nat := [16,32,48,51,55,60,62,63,64,75,128,140]
private def group2 : List Nat := [176,179,180,183,188,191,192,195,200,203,224,227]
private def group3 : List Nat := [240,243,244,247,256,512,768,1024,1792,2048,2816,2864]
private def group4 : List Nat := [2996,2999,3040,3043,3056,3059,3060,3063,3072,3328,3584,3840]
private def group5 : List Nat := [4096,4288,8192,12288,12299,12352,12363,15360,16384,16432,16435,19200]
private def group6 : List Nat := [19203,19214,19215,19248,19251,19262,19263,32768,35840,45056,45824,46080]
private def group7 : List Nat := [46848,48128,48896,49152,49168,49376,49392,49395,49396,49399,49920,51200]
private def group8 : List Nat := [51383,51424,51447,51968,52151,52192,52208,52211,52212,52215,57344,57355]
private def group9 : List Nat := [57536,57544,57547,61440,61451,61632,61643]
def catalog := group0++group1++group2++group3++group4++group5++group6++group7++group8++group9
def weight : Nat → Nat
  | 0 => 0
  | 1 => 32
  | 2 => 20
  | 3 => 42
  | 4 => 25
  | 7 => 55
  | 8 => 25
  | 11 => 55
  | 12 => 25
  | 13 => 45
  | 14 => 32
  | 15 => 55
  | 16 => 25
  | 32 => 13
  | 48 => 25
  | 51 => 61
  | 55 => 74
  | 60 => 36
  | 62 => 50
  | 63 => 74
  | 64 => 20
  | 75 => 71
  | 128 => 20
  | 140 => 38
  | 176 => 32
  | 179 => 61
  | 180 => 44
  | 183 => 74
  | 188 => 44
  | 191 => 74
  | 192 => 20
  | 195 => 59
  | 200 => 38
  | 203 => 71
  | 224 => 20
  | 227 => 59
  | 240 => 32
  | 243 => 61
  | 244 => 44
  | 247 => 74
  | 256 => 20
  | 512 => 20
  | 768 => 32
  | 1024 => 20
  | 1792 => 34
  | 2048 => 20
  | 2816 => 34
  | 2864 => 57
  | 2996 => 76
  | 2999 => 106
  | 3040 => 52
  | 3043 => 91
  | 3056 => 64
  | 3059 => 93
  | 3060 => 76
  | 3063 => 106
  | 3072 => 20
  | 3328 => 28
  | 3584 => 29
  | 3840 => 34
  | 4096 => 20
  | 4288 => 35
  | 8192 => 16
  | 12288 => 25
  | 12299 => 77
  | 12352 => 42
  | 12363 => 93
  | 15360 => 25
  | 16384 => 32
  | 16432 => 49
  | 16435 => 85
  | 19200 => 57
  | 19203 => 86
  | 19214 => 77
  | 19215 => 98
  | 19248 => 68
  | 19251 => 104
  | 19262 => 93
  | 19263 => 117
  | 32768 => 25
  | 35840 => 35
  | 45056 => 42
  | 45824 => 57
  | 46080 => 42
  | 46848 => 57
  | 48128 => 42
  | 48896 => 57
  | 49152 => 32
  | 49168 => 49
  | 49376 => 47
  | 49392 => 57
  | 49395 => 86
  | 49396 => 68
  | 49399 => 99
  | 49920 => 47
  | 51200 => 42
  | 51383 => 100
  | 51424 => 57
  | 51447 => 100
  | 51968 => 57
  | 52151 => 118
  | 52192 => 63
  | 52208 => 76
  | 52211 => 105
  | 52212 => 87
  | 52215 => 118
  | 57344 => 32
  | 57355 => 79
  | 57536 => 47
  | 57544 => 65
  | 57547 => 96
  | 61440 => 42
  | 61451 => 80
  | 61632 => 57
  | 61643 => 97
  | _ => 0

def Valid (m : Nat) := m∈catalog
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (m∈catalog))

private def check (m : Nat) :=
  decide ((digits m).length≤weight m) && (List.range 4).all fun h =>
    decide (Valid (child h m 0) ∧ Valid (child h m 1) ∧
      16*(weight (child h m 0)+weight (child h m 1))≤21*weight m)

private theorem checked0 : group0.all check=true := by decide +kernel
private theorem checked1 : group1.all check=true := by decide +kernel
private theorem checked2 : group2.all check=true := by decide +kernel
private theorem checked3 : group3.all check=true := by decide +kernel
private theorem checked4 : group4.all check=true := by decide +kernel
private theorem checked5 : group5.all check=true := by decide +kernel
private theorem checked6 : group6.all check=true := by decide +kernel
private theorem checked7 : group7.all check=true := by decide +kernel
private theorem checked8 : group8.all check=true := by decide +kernel
private theorem checked9 : group9.all check=true := by decide +kernel

private theorem checked : catalog.all check=true := by
  simp only [catalog,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,Bool.true_and]

private theorem rules (m : Nat) (mem : Valid m) :
    (digits m).length≤weight m ∧ ∀ h, h<4 →
      Valid (child h m 0) ∧ Valid (child h m 1) ∧
        16*(weight (child h m 0)+weight (child h m 1))≤21*weight m := by
  have key := List.all_eq_true.mp checked m mem
  have p := Bool.and_eq_true_iff.mp key
  refine ⟨of_decide_eq_true p.1,?_⟩
  intro h inside
  exact of_decide_eq_true (List.all_eq_true.mp p.2 h (List.mem_range.mpr inside))

theorem mass_bound (n q m : Nat) (mem : Valid m) :
    (cover n q m).length*16^n≤weight m*21^n :=
  weighted weight Valid (fun a ha => (rules a ha).1) (fun a ha => (rules a ha).2) n q m mem

theorem black_seed (w : Nat → Bool) (n : Nat) :
    rows w 1 n∈cover n 0 2 ∧ (cover n 0 2).length*16^n≤20*21^n :=
  ⟨complete w n 0 2 1 (by decide +kernel),mass_bound n 0 2 (by decide +kernel)⟩

private theorem single_digits : ∀ r : Fin 16, Valid (2^r.val) ∧ weight (2^r.val)≤32 := by decide +kernel

/-- One explicitly bounded list works for all driving histories of
any fixed starting western integer, regardless of its width. -/
theorem universal (x n : Nat) :
    ∃ L : List Nat, (∀ w : Nat → Bool, rows w x n∈L) ∧ L.length*16^n≤32*21^n := by
  let r := x%16
  let m := 2^r
  have hr : r<16 := Nat.mod_lt _ (by decide)
  have info := single_digits ⟨r,hr⟩
  refine ⟨cover n (x/16) m,?_,Nat.le_trans (mass_bound n (x/16) m info.1) (Nat.mul_le_mul_right _ info.2)⟩
  intro w
  apply complete
  apply List.mem_map.mpr
  refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr hr,?_⟩,?_⟩
  · simp [m,Nat.testBit_two_pow]
  · dsimp only [r]
    omega

#print axioms mass_bound
#print axioms black_seed
#print axioms universal
end W51.WallGridCertificate
