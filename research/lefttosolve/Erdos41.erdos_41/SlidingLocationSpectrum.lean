module
prelude
public import SlidingSitePiece

@[expose] public section
namespace Erdos41.SlidingLocationSpectrum
open CrossingHorizon CrossingBoxes WideDyadicHarmonic SlidingRankList SlidingSitePiece
open CubicDeletionBox (pick pick_mem pick_nodup)

/-- Count all members of one family across locations and scales.
Origins can overlap between different exponents. Windows of the same
length in the family are pairwise disjoint. -/
theorem bound (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K J p : Nat) (late : 8192*(d*(p+1))<J)
    (ss : List Pair) (nd : ss.Nodup) (apart : separateOrigins ss)
    (where_ : ∀s∈ss,J≤s.1 ∧ s.1≤2*J) (few : ∀s∈ss,(ranks f K (2^s.1) s.2).length≤p) :
    ss.length≤2097152*d*(p+1)*(K+1) := by
  let P := p+1
  let D := d*P
  have dpos : 0<D := Nat.mul_pos dp (Nat.succ_pos _)
  have pD : P≤D := Nat.le_mul_of_pos_left _ dp
  change 8192*D<J at late
  let B := J/4+1
  let U := fun c => J+(c+1)*B
  let bucket := fun v => (v-J)/B
  have bp : 0<B := Nat.succ_pos _
  have rem := Nat.mod_add_div J 4
  have remSmall := Nat.mod_lt J (by decide : 0<4)
  have jB : J<4*B := by dsimp [B]; omega
  have short : 2*B≤J := by dsimp [B]; omega
  have gap : 256*P≤J-2*B := by dsimp [B]; omega
  have powcap : 4096*d*P≤2^J := by
    have norm : 4096*d*P=4096*D := by dsimp [D]; ac_rfl
    have enough := Nat.lt_pow_self (n:=J) (a:=2) (by decide)
    rw [norm]; omega
  have powOffset : 256*P*4^B≤2^J := by
    have step := Nat.le_trans gap (Nat.le_of_lt (Nat.lt_pow_self (n:=J-2*B) (a:=2) (by decide)))
    have paid := Nat.mul_le_mul_right (4^B) step
    have eq : 4^B=2^(2*B) := by rw [Nat.pow_mul]
    rw [eq,←Nat.pow_add,show J-2*B+2*B=J by omega] at paid
    rw [eq]; exact paid
  have position (v : Nat) (lo : J≤v) (hi : v≤2*J) :
      bucket v<4 ∧ v≤U (bucket v) ∧ U (bucket v)-v≤B := by
    let c := bucket v
    have q := Nat.mod_add_div (v-J) B
    change (v-J)%B+B*c=v-J at q
    have r := Nat.mod_lt (v-J) bp
    have tag : c<4 := (Nat.div_lt_iff_lt_mul bp).2 (by omega)
    have eq : U c=J+B*c+B := by dsimp only [U]; rw [Nat.succ_mul,Nat.mul_comm c B]; omega
    change c<4 ∧ v≤U c ∧ U c-v≤B
    rw [eq]; omega
  let ys := fun c => pick (fun s : Pair => bucket s.1=c) ss
  let C := 524288*d*(p+1)*(K+1)
  have part (c : Nat) : (ys c).length≤C := by
    have eq : U c=J+c*B+B := by dsimp only [U]; rw [Nat.succ_mul]; omega
    have order : J≤U c-B := by rw [eq]; omega
    have size := Nat.pow_le_pow_right (by decide : 0<2) order
    apply SlidingSitePiece.bound f inc valid dp cap K p (U c) B (by rw [eq]; omega)
      (Nat.le_trans powcap size) (Nat.le_trans powOffset size) (ys c) (pick_nodup _ nd)
    · intro s hs t ht ne same
      exact apart s (pick_mem.mp hs).1 t (pick_mem.mp ht).1 ne same
    · intro s hs
      obtain ⟨source,label⟩ := pick_mem.mp hs
      obtain ⟨lo,hi⟩ := where_ s source
      obtain ⟨_,lu,ul⟩ := position s.1 lo hi
      rw [label] at lu ul
      omega
    · intro s hs; exact few s (pick_mem.mp hs).1
  let dst := family (List.range 4) ys
  have put := CubicDeletionCode.injection ss dst (fun s => (bucket s.1,s)) nd
    (by
      intro s hs
      obtain ⟨lo,hi⟩ := where_ s hs
      exact mem_family.mpr ⟨List.mem_range.mpr (position s.1 lo hi).1,pick_mem.mpr ⟨hs,rfl⟩⟩)
    (fun _ _ _ _ eq => congrArg Prod.snd eq)
  have limit := CubicGapCharge.measure_cap (List.range 4) (fun c => (ys c).length) C (fun c _ => part c)
  rw [List.length_range] at limit
  change ss.length≤(family (List.range 4) ys).length at put
  rw [family_measure] at put
  have coefficient : 4*C=2097152*d*(p+1)*(K+1) := by dsimp only [C]; grind only
  rw [coefficient] at limit
  exact Nat.le_trans put limit

end Erdos41.SlidingLocationSpectrum
#print axioms Erdos41.SlidingLocationSpectrum.bound
