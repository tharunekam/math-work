import PhysicalGraphBits

namespace Erdos132.PhysicalGraphSeeds
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphBits

def nSites (matching : Bool) := if matching then 6 else 5
def nBits (matching : Bool) := if matching then 12 else 7
def optional (matching : Bool) : Array (Nat × Nat) := if matching then
  #[(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)] else #[(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4)]
def forced (matching : Bool) (i j : Nat) : Bool :=
  if matching then ([(0,1),(2,3),(4,5)] : List (Nat × Nat)).contains (min i j,max i j)
  else ([(0,1),(1,2),(3,4)] : List (Nat × Nat)).contains (min i j,max i j)
def position (m : Bool) (i j : Nat) := (optional m).toList.idxOf (min i j,max i j)
def expected (m : Bool) (k i j : Nat) : Bool :=
  if i=j then false else if forced m i j then true else k.testBit (position m i j)

def compare (m : Bool) (k : Nat) : Bool :=
  let g := seed m k
  g.size==nSites m && (indices (nSites m)).all (fun i =>
    (indices (nSites m)).all (fun j => adjacent g i j==expected m k i j))

def optional_table (m : Bool) : Bool :=
  (indices (nSites m)).all (fun i => (indices (nSites m)).all (fun j =>
    i==j || forced m i j || (decide (position m i j<nBits m) &&
      (optional m)[position m i j]! == (min i j,max i j))))

theorem optional_correct (m : Bool) (i j : Nat) (hi : i<nSites m) (hj : j<nSites m)
    (ne : i≠j) (h : forced m i j=false) :
    position m i j<nBits m ∧ (optional m)[position m i j]! = (min i j,max i j) := by
  have table : optional_table m=true := by cases m <;> decide +kernel
  have row := List.all_eq_true.mp table i (List.mem_range.mpr hi)
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  simpa [ne,h] using cell

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem g_false_0 : (List.range 64).all (fun k => compare false (0+k))=true := by decide +kernel
private theorem g_false_64 : (List.range 64).all (fun k => compare false (64+k))=true := by decide +kernel
private theorem g_true_0 : (List.range 64).all (fun k => compare true (0+k))=true := by decide +kernel
private theorem g_true_64 : (List.range 64).all (fun k => compare true (64+k))=true := by decide +kernel
private theorem g_true_128 : (List.range 64).all (fun k => compare true (128+k))=true := by decide +kernel
private theorem g_true_192 : (List.range 64).all (fun k => compare true (192+k))=true := by decide +kernel
private theorem g_true_256 : (List.range 64).all (fun k => compare true (256+k))=true := by decide +kernel
private theorem g_true_320 : (List.range 64).all (fun k => compare true (320+k))=true := by decide +kernel
private theorem g_true_384 : (List.range 64).all (fun k => compare true (384+k))=true := by decide +kernel
private theorem g_true_448 : (List.range 64).all (fun k => compare true (448+k))=true := by decide +kernel
private theorem g_true_512 : (List.range 64).all (fun k => compare true (512+k))=true := by decide +kernel
private theorem g_true_576 : (List.range 64).all (fun k => compare true (576+k))=true := by decide +kernel
private theorem g_true_640 : (List.range 64).all (fun k => compare true (640+k))=true := by decide +kernel
private theorem g_true_704 : (List.range 64).all (fun k => compare true (704+k))=true := by decide +kernel
private theorem g_true_768 : (List.range 64).all (fun k => compare true (768+k))=true := by decide +kernel
private theorem g_true_832 : (List.range 64).all (fun k => compare true (832+k))=true := by decide +kernel
private theorem g_true_896 : (List.range 64).all (fun k => compare true (896+k))=true := by decide +kernel
private theorem g_true_960 : (List.range 64).all (fun k => compare true (960+k))=true := by decide +kernel
private theorem g_true_1024 : (List.range 64).all (fun k => compare true (1024+k))=true := by decide +kernel
private theorem g_true_1088 : (List.range 64).all (fun k => compare true (1088+k))=true := by decide +kernel
private theorem g_true_1152 : (List.range 64).all (fun k => compare true (1152+k))=true := by decide +kernel
private theorem g_true_1216 : (List.range 64).all (fun k => compare true (1216+k))=true := by decide +kernel
private theorem g_true_1280 : (List.range 64).all (fun k => compare true (1280+k))=true := by decide +kernel
private theorem g_true_1344 : (List.range 64).all (fun k => compare true (1344+k))=true := by decide +kernel
private theorem g_true_1408 : (List.range 64).all (fun k => compare true (1408+k))=true := by decide +kernel
private theorem g_true_1472 : (List.range 64).all (fun k => compare true (1472+k))=true := by decide +kernel
private theorem g_true_1536 : (List.range 64).all (fun k => compare true (1536+k))=true := by decide +kernel
private theorem g_true_1600 : (List.range 64).all (fun k => compare true (1600+k))=true := by decide +kernel
private theorem g_true_1664 : (List.range 64).all (fun k => compare true (1664+k))=true := by decide +kernel
private theorem g_true_1728 : (List.range 64).all (fun k => compare true (1728+k))=true := by decide +kernel
private theorem g_true_1792 : (List.range 64).all (fun k => compare true (1792+k))=true := by decide +kernel
private theorem g_true_1856 : (List.range 64).all (fun k => compare true (1856+k))=true := by decide +kernel
private theorem g_true_1920 : (List.range 64).all (fun k => compare true (1920+k))=true := by decide +kernel
private theorem g_true_1984 : (List.range 64).all (fun k => compare true (1984+k))=true := by decide +kernel
private theorem g_true_2048 : (List.range 64).all (fun k => compare true (2048+k))=true := by decide +kernel
private theorem g_true_2112 : (List.range 64).all (fun k => compare true (2112+k))=true := by decide +kernel
private theorem g_true_2176 : (List.range 64).all (fun k => compare true (2176+k))=true := by decide +kernel
private theorem g_true_2240 : (List.range 64).all (fun k => compare true (2240+k))=true := by decide +kernel
private theorem g_true_2304 : (List.range 64).all (fun k => compare true (2304+k))=true := by decide +kernel
private theorem g_true_2368 : (List.range 64).all (fun k => compare true (2368+k))=true := by decide +kernel
private theorem g_true_2432 : (List.range 64).all (fun k => compare true (2432+k))=true := by decide +kernel
private theorem g_true_2496 : (List.range 64).all (fun k => compare true (2496+k))=true := by decide +kernel
private theorem g_true_2560 : (List.range 64).all (fun k => compare true (2560+k))=true := by decide +kernel
private theorem g_true_2624 : (List.range 64).all (fun k => compare true (2624+k))=true := by decide +kernel
private theorem g_true_2688 : (List.range 64).all (fun k => compare true (2688+k))=true := by decide +kernel
private theorem g_true_2752 : (List.range 64).all (fun k => compare true (2752+k))=true := by decide +kernel
private theorem g_true_2816 : (List.range 64).all (fun k => compare true (2816+k))=true := by decide +kernel
private theorem g_true_2880 : (List.range 64).all (fun k => compare true (2880+k))=true := by decide +kernel
private theorem g_true_2944 : (List.range 64).all (fun k => compare true (2944+k))=true := by decide +kernel
private theorem g_true_3008 : (List.range 64).all (fun k => compare true (3008+k))=true := by decide +kernel
private theorem g_true_3072 : (List.range 64).all (fun k => compare true (3072+k))=true := by decide +kernel
private theorem g_true_3136 : (List.range 64).all (fun k => compare true (3136+k))=true := by decide +kernel
private theorem g_true_3200 : (List.range 64).all (fun k => compare true (3200+k))=true := by decide +kernel
private theorem g_true_3264 : (List.range 64).all (fun k => compare true (3264+k))=true := by decide +kernel
private theorem g_true_3328 : (List.range 64).all (fun k => compare true (3328+k))=true := by decide +kernel
private theorem g_true_3392 : (List.range 64).all (fun k => compare true (3392+k))=true := by decide +kernel
private theorem g_true_3456 : (List.range 64).all (fun k => compare true (3456+k))=true := by decide +kernel
private theorem g_true_3520 : (List.range 64).all (fun k => compare true (3520+k))=true := by decide +kernel
private theorem g_true_3584 : (List.range 64).all (fun k => compare true (3584+k))=true := by decide +kernel
private theorem g_true_3648 : (List.range 64).all (fun k => compare true (3648+k))=true := by decide +kernel
private theorem g_true_3712 : (List.range 64).all (fun k => compare true (3712+k))=true := by decide +kernel
private theorem g_true_3776 : (List.range 64).all (fun k => compare true (3776+k))=true := by decide +kernel
private theorem g_true_3840 : (List.range 64).all (fun k => compare true (3840+k))=true := by decide +kernel
private theorem g_true_3904 : (List.range 64).all (fun k => compare true (3904+k))=true := by decide +kernel
private theorem g_true_3968 : (List.range 64).all (fun k => compare true (3968+k))=true := by decide +kernel
private theorem g_true_4032 : (List.range 64).all (fun k => compare true (4032+k))=true := by decide +kernel

private theorem localize {p : Nat→Bool} {a k : Nat}
    (ok : (List.range 64).all (fun j => p (a+j))=true) (lo : a≤k) (hi : k<a+64) : p k=true := by
  have atK := List.all_eq_true.mp ok (k-a) (List.mem_range.mpr (by omega))
  have index : a+(k-a)=k := by omega
  rwa [index] at atK
private theorem word_false (k : Nat) (hk : k<128) : compare false k=true := by
  by_cases split_64 : k<64
  · exact localize g_false_0 (by omega) (by omega)
  · exact localize g_false_64 (by omega) (by omega)
private theorem word_true (k : Nat) (hk : k<4096) : compare true k=true := by
  by_cases split_2048 : k<2048
  · by_cases split_1024 : k<1024
    · by_cases split_512 : k<512
      · by_cases split_256 : k<256
        · by_cases split_128 : k<128
          · by_cases split_64 : k<64
            · exact localize g_true_0 (by omega) (by omega)
            · exact localize g_true_64 (by omega) (by omega)
          · by_cases split_192 : k<192
            · exact localize g_true_128 (by omega) (by omega)
            · exact localize g_true_192 (by omega) (by omega)
        · by_cases split_384 : k<384
          · by_cases split_320 : k<320
            · exact localize g_true_256 (by omega) (by omega)
            · exact localize g_true_320 (by omega) (by omega)
          · by_cases split_448 : k<448
            · exact localize g_true_384 (by omega) (by omega)
            · exact localize g_true_448 (by omega) (by omega)
      · by_cases split_768 : k<768
        · by_cases split_640 : k<640
          · by_cases split_576 : k<576
            · exact localize g_true_512 (by omega) (by omega)
            · exact localize g_true_576 (by omega) (by omega)
          · by_cases split_704 : k<704
            · exact localize g_true_640 (by omega) (by omega)
            · exact localize g_true_704 (by omega) (by omega)
        · by_cases split_896 : k<896
          · by_cases split_832 : k<832
            · exact localize g_true_768 (by omega) (by omega)
            · exact localize g_true_832 (by omega) (by omega)
          · by_cases split_960 : k<960
            · exact localize g_true_896 (by omega) (by omega)
            · exact localize g_true_960 (by omega) (by omega)
    · by_cases split_1536 : k<1536
      · by_cases split_1280 : k<1280
        · by_cases split_1152 : k<1152
          · by_cases split_1088 : k<1088
            · exact localize g_true_1024 (by omega) (by omega)
            · exact localize g_true_1088 (by omega) (by omega)
          · by_cases split_1216 : k<1216
            · exact localize g_true_1152 (by omega) (by omega)
            · exact localize g_true_1216 (by omega) (by omega)
        · by_cases split_1408 : k<1408
          · by_cases split_1344 : k<1344
            · exact localize g_true_1280 (by omega) (by omega)
            · exact localize g_true_1344 (by omega) (by omega)
          · by_cases split_1472 : k<1472
            · exact localize g_true_1408 (by omega) (by omega)
            · exact localize g_true_1472 (by omega) (by omega)
      · by_cases split_1792 : k<1792
        · by_cases split_1664 : k<1664
          · by_cases split_1600 : k<1600
            · exact localize g_true_1536 (by omega) (by omega)
            · exact localize g_true_1600 (by omega) (by omega)
          · by_cases split_1728 : k<1728
            · exact localize g_true_1664 (by omega) (by omega)
            · exact localize g_true_1728 (by omega) (by omega)
        · by_cases split_1920 : k<1920
          · by_cases split_1856 : k<1856
            · exact localize g_true_1792 (by omega) (by omega)
            · exact localize g_true_1856 (by omega) (by omega)
          · by_cases split_1984 : k<1984
            · exact localize g_true_1920 (by omega) (by omega)
            · exact localize g_true_1984 (by omega) (by omega)
  · by_cases split_3072 : k<3072
    · by_cases split_2560 : k<2560
      · by_cases split_2304 : k<2304
        · by_cases split_2176 : k<2176
          · by_cases split_2112 : k<2112
            · exact localize g_true_2048 (by omega) (by omega)
            · exact localize g_true_2112 (by omega) (by omega)
          · by_cases split_2240 : k<2240
            · exact localize g_true_2176 (by omega) (by omega)
            · exact localize g_true_2240 (by omega) (by omega)
        · by_cases split_2432 : k<2432
          · by_cases split_2368 : k<2368
            · exact localize g_true_2304 (by omega) (by omega)
            · exact localize g_true_2368 (by omega) (by omega)
          · by_cases split_2496 : k<2496
            · exact localize g_true_2432 (by omega) (by omega)
            · exact localize g_true_2496 (by omega) (by omega)
      · by_cases split_2816 : k<2816
        · by_cases split_2688 : k<2688
          · by_cases split_2624 : k<2624
            · exact localize g_true_2560 (by omega) (by omega)
            · exact localize g_true_2624 (by omega) (by omega)
          · by_cases split_2752 : k<2752
            · exact localize g_true_2688 (by omega) (by omega)
            · exact localize g_true_2752 (by omega) (by omega)
        · by_cases split_2944 : k<2944
          · by_cases split_2880 : k<2880
            · exact localize g_true_2816 (by omega) (by omega)
            · exact localize g_true_2880 (by omega) (by omega)
          · by_cases split_3008 : k<3008
            · exact localize g_true_2944 (by omega) (by omega)
            · exact localize g_true_3008 (by omega) (by omega)
    · by_cases split_3584 : k<3584
      · by_cases split_3328 : k<3328
        · by_cases split_3200 : k<3200
          · by_cases split_3136 : k<3136
            · exact localize g_true_3072 (by omega) (by omega)
            · exact localize g_true_3136 (by omega) (by omega)
          · by_cases split_3264 : k<3264
            · exact localize g_true_3200 (by omega) (by omega)
            · exact localize g_true_3264 (by omega) (by omega)
        · by_cases split_3456 : k<3456
          · by_cases split_3392 : k<3392
            · exact localize g_true_3328 (by omega) (by omega)
            · exact localize g_true_3392 (by omega) (by omega)
          · by_cases split_3520 : k<3520
            · exact localize g_true_3456 (by omega) (by omega)
            · exact localize g_true_3520 (by omega) (by omega)
      · by_cases split_3840 : k<3840
        · by_cases split_3712 : k<3712
          · by_cases split_3648 : k<3648
            · exact localize g_true_3584 (by omega) (by omega)
            · exact localize g_true_3648 (by omega) (by omega)
          · by_cases split_3776 : k<3776
            · exact localize g_true_3712 (by omega) (by omega)
            · exact localize g_true_3776 (by omega) (by omega)
        · by_cases split_3968 : k<3968
          · by_cases split_3904 : k<3904
            · exact localize g_true_3840 (by omega) (by omega)
            · exact localize g_true_3904 (by omega) (by omega)
          · by_cases split_4032 : k<4032
            · exact localize g_true_3968 (by omega) (by omega)
            · exact localize g_true_4032 (by omega) (by omega)

theorem exact_seed (m : Bool) (k : Nat) (hk : k<2^(nBits m)) :
    (seed m k).size=nSites m ∧ ∀i<nSites m,∀j<nSites m,adjacent (seed m k) i j=expected m k i j := by
  have ok : compare m k=true := by
    cases m with
    | false => exact word_false k hk
    | true => exact word_true k hk
  have and := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq and.1,?_⟩
  intro i hi j hj
  have row := List.all_eq_true.mp and.2 i (List.mem_range.mpr hi)
  exact eq_of_beq (List.all_eq_true.mp row j (List.mem_range.mpr hj))

end Erdos132.PhysicalGraphSeeds
#print axioms Erdos132.PhysicalGraphSeeds.optional_correct
#print axioms Erdos132.PhysicalGraphSeeds.exact_seed
