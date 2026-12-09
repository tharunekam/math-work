import Mathlib

namespace WilsonSixPrimeTable
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def multipliers : List ℕ := [36465,17017,34034,23205,19635,12155,24310,30030,14586,43758,39270,38896,31603,26741,15015,38675,15470,7735,30940,4862,7293,41327,9724,21879,37128,26180,6545,32725,13090,27846,35343,11781,31416,9945,33150,4420,27625,17238,40443,25025,40040,10010,3094,21658,24752,9282,35035,5005,20020,25415,13923,29835,18326,4641,37961,35581,12376,32708,6630,11492,22100,20111,43316,5610,36244,34697,40885,38335,18700,13039,1547,3315,39338,23868,20570,935,19006,42211,28798,20944,35700,1309,36686,32351,32045,8840,21216,26554,6919,12716,29733,41548,7854,32266,42823,36278,33660,9163,25228,41633,21840,36855,33033,35088,39508,40698,1190,43435,4284,23749,24480,20179,4845,10472,42245,17374,22610,39814,30107,26537,43180,39253,31773,42900,15873,23023,8008,30888,43173,2275,35893,33163,18403,22880,32813,2530,40898,7865,7150,33418,35563,44713,29575,585,34958,39358,39970,42115,2730]

def checkedRange (start count : ℕ) : Bool :=
  (List.range count).all (fun t =>
    multipliers.any (fun j => decide
      ((j*(start+t))*(j*(start+t)) ≡ j*(start+t) [MOD 255255])))

private def block0 : checkedRange 0 4096=true := by decide +kernel

#print axioms block0

private def block1 : checkedRange 4096 4096=true := by decide +kernel

#print axioms block1

private def block2 : checkedRange 8192 4096=true := by decide +kernel

#print axioms block2

private def block3 : checkedRange 12288 4096=true := by decide +kernel

#print axioms block3

private def block4 : checkedRange 16384 4096=true := by decide +kernel

#print axioms block4

private def block5 : checkedRange 20480 4096=true := by decide +kernel

#print axioms block5

private def block6 : checkedRange 24576 4096=true := by decide +kernel

#print axioms block6

private def block7 : checkedRange 28672 4096=true := by decide +kernel

#print axioms block7

private def block8 : checkedRange 32768 4096=true := by decide +kernel

#print axioms block8

private def block9 : checkedRange 36864 4096=true := by decide +kernel

#print axioms block9

private def block10 : checkedRange 40960 4096=true := by decide +kernel

#print axioms block10

private def block11 : checkedRange 45056 4096=true := by decide +kernel

#print axioms block11

private def block12 : checkedRange 49152 4096=true := by decide +kernel

#print axioms block12

private def block13 : checkedRange 53248 4096=true := by decide +kernel

#print axioms block13

private def block14 : checkedRange 57344 4096=true := by decide +kernel

#print axioms block14

private def block15 : checkedRange 61440 4096=true := by decide +kernel

#print axioms block15

private def block16 : checkedRange 65536 4096=true := by decide +kernel

#print axioms block16

private def block17 : checkedRange 69632 4096=true := by decide +kernel

#print axioms block17

private def block18 : checkedRange 73728 4096=true := by decide +kernel

#print axioms block18

private def block19 : checkedRange 77824 4096=true := by decide +kernel

#print axioms block19

private def block20 : checkedRange 81920 4096=true := by decide +kernel

#print axioms block20

private def block21 : checkedRange 86016 4096=true := by decide +kernel

#print axioms block21

private def block22 : checkedRange 90112 4096=true := by decide +kernel

#print axioms block22

private def block23 : checkedRange 94208 4096=true := by decide +kernel

#print axioms block23

private def block24 : checkedRange 98304 4096=true := by decide +kernel

#print axioms block24

private def block25 : checkedRange 102400 4096=true := by decide +kernel

#print axioms block25

private def block26 : checkedRange 106496 4096=true := by decide +kernel

#print axioms block26

private def block27 : checkedRange 110592 4096=true := by decide +kernel

#print axioms block27

private def block28 : checkedRange 114688 4096=true := by decide +kernel

#print axioms block28

private def block29 : checkedRange 118784 4096=true := by decide +kernel

#print axioms block29

private def block30 : checkedRange 122880 4096=true := by decide +kernel

#print axioms block30

private def block31 : checkedRange 126976 4096=true := by decide +kernel

#print axioms block31

private def block32 : checkedRange 131072 4096=true := by decide +kernel

#print axioms block32

private def block33 : checkedRange 135168 4096=true := by decide +kernel

#print axioms block33

private def block34 : checkedRange 139264 4096=true := by decide +kernel

#print axioms block34

private def block35 : checkedRange 143360 4096=true := by decide +kernel

#print axioms block35

private def block36 : checkedRange 147456 4096=true := by decide +kernel

#print axioms block36

private def block37 : checkedRange 151552 4096=true := by decide +kernel

#print axioms block37

private def block38 : checkedRange 155648 4096=true := by decide +kernel

#print axioms block38

private def block39 : checkedRange 159744 4096=true := by decide +kernel

#print axioms block39

private def block40 : checkedRange 163840 4096=true := by decide +kernel

#print axioms block40

private def block41 : checkedRange 167936 4096=true := by decide +kernel

#print axioms block41

private def block42 : checkedRange 172032 4096=true := by decide +kernel

#print axioms block42

private def block43 : checkedRange 176128 4096=true := by decide +kernel

#print axioms block43

private def block44 : checkedRange 180224 4096=true := by decide +kernel

#print axioms block44

private def block45 : checkedRange 184320 4096=true := by decide +kernel

#print axioms block45

private def block46 : checkedRange 188416 4096=true := by decide +kernel

#print axioms block46

private def block47 : checkedRange 192512 4096=true := by decide +kernel

#print axioms block47

private def block48 : checkedRange 196608 4096=true := by decide +kernel

#print axioms block48

private def block49 : checkedRange 200704 4096=true := by decide +kernel

#print axioms block49

private def block50 : checkedRange 204800 4096=true := by decide +kernel

#print axioms block50

private def block51 : checkedRange 208896 4096=true := by decide +kernel

#print axioms block51

private def block52 : checkedRange 212992 4096=true := by decide +kernel

#print axioms block52

private def block53 : checkedRange 217088 4096=true := by decide +kernel

#print axioms block53

private def block54 : checkedRange 221184 4096=true := by decide +kernel

#print axioms block54

private def block55 : checkedRange 225280 4096=true := by decide +kernel

#print axioms block55

private def block56 : checkedRange 229376 4096=true := by decide +kernel

#print axioms block56

private def block57 : checkedRange 233472 4096=true := by decide +kernel

#print axioms block57

private def block58 : checkedRange 237568 4096=true := by decide +kernel

#print axioms block58

private def block59 : checkedRange 241664 4096=true := by decide +kernel

#print axioms block59

private def block60 : checkedRange 245760 4096=true := by decide +kernel

#print axioms block60

private def block61 : checkedRange 249856 4096=true := by decide +kernel

#print axioms block61

private def block62 : checkedRange 253952 1303=true := by decide +kernel

#print axioms block62

private theorem all_blocks (b : Fin 63) :
    checkedRange (b.val*4096) (min 4096 (255255-b.val*4096))=true := by
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62

/-- Every residue, including every nonunit, has a positive multiplier in
the fixed finite list. The closed blocks cover all 255255 cases. -/
theorem cover (u : Fin 255255) :
    multipliers.any (fun j =>
      decide ((j*u.val)*(j*u.val) ≡ j*u.val [MOD 255255]))=true := by
  have quotient : u.val/4096<63 := by omega
  have division := Nat.mod_add_div u.val 4096
  have remainder : u.val%4096<min 4096 (255255-(u.val/4096)*4096) := by omega
  have pass := all_blocks ⟨u.val/4096,quotient⟩
  unfold checkedRange at pass
  have checked := List.all_eq_true.mp pass (u.val%4096) (List.mem_range.mpr remainder)
  have recover : (u.val/4096)*4096+u.val%4096=u.val := by omega
  simpa only [recover] using checked

theorem bounds : ∀j∈multipliers,0<j ∧ j≤44713 := by decide +kernel

#print axioms cover
#print axioms bounds
end WilsonSixPrimeTable
