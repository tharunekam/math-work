import Lean.Elab.Tactic.Omega

namespace W113.VegaPhysicalFolds
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def sourceRow : Nat → Nat
  | 0 => 1176
  | 1 => 1200
  | 2 => 1248
  | 3 => 2401
  | 4 => 2371
  | 5 => 526
  | 6 => 540
  | 7 => 4359
  | 8 => 664
  | 9 => 5472
  | 10 => 2567
  | 11 => 5144
  | 12 => 2688
  | _ => 0

def vegaRow : Nat → Nat
  | 0 => 300
  | 1 => 312
  | 2 => 593
  | 3 => 579
  | 4 => 1158
  | 5 => 3139
  | 6 => 4268
  | 7 => 2384
  | 8 => 4739
  | 9 => 3340
  | 10 => 4656
  | 11 => 4768
  | 12 => 3392
  | _ => 0

def andrasfaiRow : Nat → Nat
  | 0 => 240
  | 1 => 480
  | 2 => 960
  | 3 => 1920
  | 4 => 1793
  | 5 => 1539
  | 6 => 1031
  | 7 => 15
  | 8 => 30
  | 9 => 60
  | 10 => 120
  | _ => 0

structure Fold where
  mask : Nat
  toVega : Bool
  packed : Nat

def image (r : Fold) (i : Nat) : Nat := (r.packed >>> (4*i)) &&& 15
def targetSize (vega : Bool) : Nat := if vega then 13 else 11
def targetRow (vega : Bool) : Nat → Nat := if vega then vegaRow else andrasfaiRow

def catalog : List Fold := [
  ⟨7167, true, 3518873737431365⟩,
  ⟨8063, true, 2119184160982600⟩,
  ⟨8127, true, 1168197024781651⟩,
  ⟨8159, true, 3529043160928819⟩,
  ⟨8175, true, 3191300627108387⟩,
  ⟨8183, true, 3529043170361907⟩,
  ⟨8187, true, 3529043181834275⟩,
  ⟨8189, true, 3529043165123075⟩,
  ⟨3583, true, 39592141390194⟩,
  ⟨3839, true, 35734246803506⟩,
  ⟨5631, true, 562958662256690⟩,
  ⟨6142, true, 1409598118496576⟩,
  ⟨7934, true, 3559533640454160⟩,
  ⟨4095, false, 79257556091444⟩,
  ⟨6143, false, 1127566407276389⟩,
  ⟨7679, false, 379350947594804⟩,
  ⟨2047, false, 7947459838480⟩,
  ⟨4094, false, 182696507879680⟩,
  ⟨5887, false, 286424158337440⟩,
  ⟨7423, false, 1026945899119120⟩,
  ⟨7678, false, 726821888078080⟩ ]

def checked (r : Fold) : Bool := (List.range 13).all fun i =>
  if r.mask.testBit i then decide (image r i < targetSize r.toVega) &&
    (List.range 13).all fun j =>
      if r.mask.testBit j && (sourceRow i).testBit j then
        (targetRow r.toVega (image r i)).testBit (image r j) else true
  else true

private theorem all_checked : catalog.all checked = true := rfl

def allowed (m : Nat) : Bool :=
  (m==7935) || (m==8190) || (m==8191) || catalog.any fun r => (m &&& r.mask) == m

private def block (k : Nat) : Bool := (List.range 64).all fun i => allowed (64*k+i)
private theorem block0 : block 0 = true := rfl
private theorem block1 : block 1 = true := rfl
private theorem block2 : block 2 = true := rfl
private theorem block3 : block 3 = true := rfl
private theorem block4 : block 4 = true := rfl
private theorem block5 : block 5 = true := rfl
private theorem block6 : block 6 = true := rfl
private theorem block7 : block 7 = true := rfl
private theorem block8 : block 8 = true := rfl
private theorem block9 : block 9 = true := rfl
private theorem block10 : block 10 = true := rfl
private theorem block11 : block 11 = true := rfl
private theorem block12 : block 12 = true := rfl
private theorem block13 : block 13 = true := rfl
private theorem block14 : block 14 = true := rfl
private theorem block15 : block 15 = true := rfl
private theorem block16 : block 16 = true := rfl
private theorem block17 : block 17 = true := rfl
private theorem block18 : block 18 = true := rfl
private theorem block19 : block 19 = true := rfl
private theorem block20 : block 20 = true := rfl
private theorem block21 : block 21 = true := rfl
private theorem block22 : block 22 = true := rfl
private theorem block23 : block 23 = true := rfl
private theorem block24 : block 24 = true := rfl
private theorem block25 : block 25 = true := rfl
private theorem block26 : block 26 = true := rfl
private theorem block27 : block 27 = true := rfl
private theorem block28 : block 28 = true := rfl
private theorem block29 : block 29 = true := rfl
private theorem block30 : block 30 = true := rfl
private theorem block31 : block 31 = true := rfl
private theorem block32 : block 32 = true := rfl
private theorem block33 : block 33 = true := rfl
private theorem block34 : block 34 = true := rfl
private theorem block35 : block 35 = true := rfl
private theorem block36 : block 36 = true := rfl
private theorem block37 : block 37 = true := rfl
private theorem block38 : block 38 = true := rfl
private theorem block39 : block 39 = true := rfl
private theorem block40 : block 40 = true := rfl
private theorem block41 : block 41 = true := rfl
private theorem block42 : block 42 = true := rfl
private theorem block43 : block 43 = true := rfl
private theorem block44 : block 44 = true := rfl
private theorem block45 : block 45 = true := rfl
private theorem block46 : block 46 = true := rfl
private theorem block47 : block 47 = true := rfl
private theorem block48 : block 48 = true := rfl
private theorem block49 : block 49 = true := rfl
private theorem block50 : block 50 = true := rfl
private theorem block51 : block 51 = true := rfl
private theorem block52 : block 52 = true := rfl
private theorem block53 : block 53 = true := rfl
private theorem block54 : block 54 = true := rfl
private theorem block55 : block 55 = true := rfl
private theorem block56 : block 56 = true := rfl
private theorem block57 : block 57 = true := rfl
private theorem block58 : block 58 = true := rfl
private theorem block59 : block 59 = true := rfl
private theorem block60 : block 60 = true := rfl
private theorem block61 : block 61 = true := rfl
private theorem block62 : block 62 = true := rfl
private theorem block63 : block 63 = true := rfl
private theorem block64 : block 64 = true := rfl
private theorem block65 : block 65 = true := rfl
private theorem block66 : block 66 = true := rfl
private theorem block67 : block 67 = true := rfl
private theorem block68 : block 68 = true := rfl
private theorem block69 : block 69 = true := rfl
private theorem block70 : block 70 = true := rfl
private theorem block71 : block 71 = true := rfl
private theorem block72 : block 72 = true := rfl
private theorem block73 : block 73 = true := rfl
private theorem block74 : block 74 = true := rfl
private theorem block75 : block 75 = true := rfl
private theorem block76 : block 76 = true := rfl
private theorem block77 : block 77 = true := rfl
private theorem block78 : block 78 = true := rfl
private theorem block79 : block 79 = true := rfl
private theorem block80 : block 80 = true := rfl
private theorem block81 : block 81 = true := rfl
private theorem block82 : block 82 = true := rfl
private theorem block83 : block 83 = true := rfl
private theorem block84 : block 84 = true := rfl
private theorem block85 : block 85 = true := rfl
private theorem block86 : block 86 = true := rfl
private theorem block87 : block 87 = true := rfl
private theorem block88 : block 88 = true := rfl
private theorem block89 : block 89 = true := rfl
private theorem block90 : block 90 = true := rfl
private theorem block91 : block 91 = true := rfl
private theorem block92 : block 92 = true := rfl
private theorem block93 : block 93 = true := rfl
private theorem block94 : block 94 = true := rfl
private theorem block95 : block 95 = true := rfl
private theorem block96 : block 96 = true := rfl
private theorem block97 : block 97 = true := rfl
private theorem block98 : block 98 = true := rfl
private theorem block99 : block 99 = true := rfl
private theorem block100 : block 100 = true := rfl
private theorem block101 : block 101 = true := rfl
private theorem block102 : block 102 = true := rfl
private theorem block103 : block 103 = true := rfl
private theorem block104 : block 104 = true := rfl
private theorem block105 : block 105 = true := rfl
private theorem block106 : block 106 = true := rfl
private theorem block107 : block 107 = true := rfl
private theorem block108 : block 108 = true := rfl
private theorem block109 : block 109 = true := rfl
private theorem block110 : block 110 = true := rfl
private theorem block111 : block 111 = true := rfl
private theorem block112 : block 112 = true := rfl
private theorem block113 : block 113 = true := rfl
private theorem block114 : block 114 = true := rfl
private theorem block115 : block 115 = true := rfl
private theorem block116 : block 116 = true := rfl
private theorem block117 : block 117 = true := rfl
private theorem block118 : block 118 = true := rfl
private theorem block119 : block 119 = true := rfl
private theorem block120 : block 120 = true := rfl
private theorem block121 : block 121 = true := rfl
private theorem block122 : block 122 = true := rfl
private theorem block123 : block 123 = true := rfl
private theorem block124 : block 124 = true := rfl
private theorem block125 : block 125 = true := rfl
private theorem block126 : block 126 = true := rfl
private theorem block127 : block 127 = true := rfl

private theorem all_blocks : ∀ k : Nat, k < 128 → block k = true
  | 0, _ => block0
  | 1, _ => block1
  | 2, _ => block2
  | 3, _ => block3
  | 4, _ => block4
  | 5, _ => block5
  | 6, _ => block6
  | 7, _ => block7
  | 8, _ => block8
  | 9, _ => block9
  | 10, _ => block10
  | 11, _ => block11
  | 12, _ => block12
  | 13, _ => block13
  | 14, _ => block14
  | 15, _ => block15
  | 16, _ => block16
  | 17, _ => block17
  | 18, _ => block18
  | 19, _ => block19
  | 20, _ => block20
  | 21, _ => block21
  | 22, _ => block22
  | 23, _ => block23
  | 24, _ => block24
  | 25, _ => block25
  | 26, _ => block26
  | 27, _ => block27
  | 28, _ => block28
  | 29, _ => block29
  | 30, _ => block30
  | 31, _ => block31
  | 32, _ => block32
  | 33, _ => block33
  | 34, _ => block34
  | 35, _ => block35
  | 36, _ => block36
  | 37, _ => block37
  | 38, _ => block38
  | 39, _ => block39
  | 40, _ => block40
  | 41, _ => block41
  | 42, _ => block42
  | 43, _ => block43
  | 44, _ => block44
  | 45, _ => block45
  | 46, _ => block46
  | 47, _ => block47
  | 48, _ => block48
  | 49, _ => block49
  | 50, _ => block50
  | 51, _ => block51
  | 52, _ => block52
  | 53, _ => block53
  | 54, _ => block54
  | 55, _ => block55
  | 56, _ => block56
  | 57, _ => block57
  | 58, _ => block58
  | 59, _ => block59
  | 60, _ => block60
  | 61, _ => block61
  | 62, _ => block62
  | 63, _ => block63
  | 64, _ => block64
  | 65, _ => block65
  | 66, _ => block66
  | 67, _ => block67
  | 68, _ => block68
  | 69, _ => block69
  | 70, _ => block70
  | 71, _ => block71
  | 72, _ => block72
  | 73, _ => block73
  | 74, _ => block74
  | 75, _ => block75
  | 76, _ => block76
  | 77, _ => block77
  | 78, _ => block78
  | 79, _ => block79
  | 80, _ => block80
  | 81, _ => block81
  | 82, _ => block82
  | 83, _ => block83
  | 84, _ => block84
  | 85, _ => block85
  | 86, _ => block86
  | 87, _ => block87
  | 88, _ => block88
  | 89, _ => block89
  | 90, _ => block90
  | 91, _ => block91
  | 92, _ => block92
  | 93, _ => block93
  | 94, _ => block94
  | 95, _ => block95
  | 96, _ => block96
  | 97, _ => block97
  | 98, _ => block98
  | 99, _ => block99
  | 100, _ => block100
  | 101, _ => block101
  | 102, _ => block102
  | 103, _ => block103
  | 104, _ => block104
  | 105, _ => block105
  | 106, _ => block106
  | 107, _ => block107
  | 108, _ => block108
  | 109, _ => block109
  | 110, _ => block110
  | 111, _ => block111
  | 112, _ => block112
  | 113, _ => block113
  | 114, _ => block114
  | 115, _ => block115
  | 116, _ => block116
  | 117, _ => block117
  | 118, _ => block118
  | 119, _ => block119
  | 120, _ => block120
  | 121, _ => block121
  | 122, _ => block122
  | 123, _ => block123
  | 124, _ => block124
  | 125, _ => block125
  | 126, _ => block126
  | 127, _ => block127
  | n+128, h => by omega

private theorem subbit {m n : Nat} (subset : m &&& n = m) {i : Nat}
    (here : m.testBit i = true) : n.testBit i = true := by
  have e := congrArg (fun v : Nat => v.testBit i) subset
  simpa [Nat.testBit_and,here] using e

/-- Every covered support has an edge-preserving map into one of the original two graphs. -/
theorem physical_support_fold (m : Nat) (bound : m < 8192)
    (a : m ≠ 7935) (b : m ≠ 8190) (c : m ≠ 8191) :
    ∃ (v : Bool) (f : Nat → Nat),
      (∀ i, i < 13 → m.testBit i = true → f i < targetSize v) ∧
      (∀ i, i < 13 → ∀ j, j < 13 → m.testBit i = true → m.testBit j = true →
        (sourceRow i).testBit j = true → (targetRow v (f i)).testBit (f j) = true) := by
  have chunk := all_blocks (m/64) (by omega)
  have h := List.all_eq_true.mp chunk (m%64) (List.mem_range.mpr (by omega))
  have eqn : 64*(m/64)+m%64=m := by omega
  change allowed (64*(m/64)+m%64) = true at h
  rw [eqn] at h
  simp [allowed,a,b,c] at h
  obtain ⟨r, hr, sub⟩ := h
  have good := List.all_eq_true.mp all_checked r hr
  refine ⟨r.toVega, image r, ?_, ?_⟩
  · intro i hi active
    have z := List.all_eq_true.mp good i (List.mem_range.mpr hi)
    have hm := subbit sub active
    simpa [hm] using (show (if r.mask.testBit i then decide (image r i < targetSize r.toVega) else true) = true from by
      simp [hm] at z ⊢
      exact z.1)
  · intro i hi j hj activeI activeJ edge
    have z := List.all_eq_true.mp good i (List.mem_range.mpr hi)
    have hmI := subbit sub activeI
    have hmJ := subbit sub activeJ
    simp [hmI] at z
    have w := z.2 j hj
    simpa [hmJ,edge] using w

#print axioms physical_support_fold
end W113.VegaPhysicalFolds
