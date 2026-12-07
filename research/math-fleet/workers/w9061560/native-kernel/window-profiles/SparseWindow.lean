prelude
import IndexedWindow24

namespace OMA.W315FirstRed.Window.Fast.Sparse
open OMA.W315FirstRed OMA.W315FirstRed.Window OMA.W315FirstRed.Window.Fast

def pattern : Nat → Nat
  | 1 => 0x7fff
  | 2 => 0x15555555
  | 3 => 0x49249249249
  | 4 => 0x111111111111111
  | 5 => 0x421084210842108421
  | 6 => 0x1041041041041041041041
  | 7 => 0x4081020408102040810204081
  | 8 => 0x10101010101010101010101010101
  | 9 => 0x40201008040201008040201008040201
  | 10 => 0x100401004010040100401004010040100401
  | 11 => 0x400801002004008010020040080100200400801
  | 12 => 0x1001001001001001001001001001001001001001001
  | 13 => 0x4002001000800400200100080040020010008004002001
  | 14 => 0x10004001000400100040010004001000400100040010004001
  | 15 => 0x40008001000200040008001000200040008001000200040008001
  | _ => 0

private theorem sites (d : Nat) (hd : 0 < d) (hd' : d ≤ 15) (j : Fin 15) :
    Bit (pattern d) (j.val*d) := by
  have all : ∀ i j : Fin 15, Bit (pattern (i.val+1)) (j.val*(i.val+1)) := by
    unfold Bit
    decide +kernel
  have h := all ⟨d-1, by omega⟩ j
  change Bit (pattern (d-1+1)) (j.val*(d-1+1)) at h
  rwa [show d-1+1=d by omega] at h

def missing (pattern blue : Nat) := Nat.xor pattern (Nat.land pattern blue)
def first (m : Nat) := (Nat.xor m (Nat.land m (m-1))).log2

def scan (child : Board → Nat → Bool) (jump : Nat → Nat) :
    Nat → Nat → Board → Nat → Bool
  | 0, m, _, _ => m == 0
  | n+1, m, s, i =>
    if m=0 then true else
    let x := first m
    if x<218 then
      child (addRed s x) i &&
        scan child jump n (Nat.xor m (single x)) (putBlue s x) (i+jump i)
    else false

def walk (word : Nat → Nat) : Nat → Board → Nat → Bool
  | 0, _, _ => false
  | fuel+1, s, i =>
    let code := word i
    let a := code &&& 255
    let d := ((code >>> 8) &&& 15)+1
    if a+14*d<218 then
      scan (walk word fuel) (fun j => word j >>> 12) 15
        (missing (Nat.shiftLeft (pattern d) a) s.blue) s (i+1)
    else false

private theorem scan_sound {c : Nat → Bool} (hn : ¬Goal 218 c) (child : Board → Nat → Bool)
    (hc : ∀ s i, child s i=true → Valid c s → False) (jump : Nat → Nat) (n : Nat) :
    ∀ m s i z, Bit m z → c z=true → Valid c s → scan child jump n m s i=true → False := by
  induction n with
  | zero =>
    intro m s i z hm _ _ h
    have he : m=0 := by simpa [scan] using h
    simp [he,Bit] at hm
  | succ n ih =>
    intro m s i z hm rz hs h
    have nz : m≠0 := by
      intro he
      simp [he,Bit] at hm
    let x := first m
    rw [scan,if_neg nz] at h
    by_cases bound : x<218
    · rw [if_pos bound] at h
      obtain ⟨red,rest⟩ := Bool.and_eq_true_iff.mp h
      cases rx : c x with
      | true => exact hc _ _ red (addRed_valid hn hs bound rx)
      | false =>
        have ne : z≠x := by intro hz; rw [hz,rx] at rz; contradiction
        have off : (single x).testBit z = false := by
          cases hbit : (single x).testBit z with
          | false => rfl
          | true => exact False.elim (ne (bit_single.mp hbit))
        have remain : Bit (Nat.xor m (single x)) z := by
          change (Nat.xor m (single x)).testBit z=true
          change m.testBit z=true at hm
          rw [testBit_xor',hm,off]
          rfl
        exact ih _ _ _ z remain rz (putBlue_valid hs rx) rest
    · rw [if_neg bound] at h
      contradiction

private theorem walk_sound {c : Nat → Bool} (hn : ¬Goal 218 c) (word : Nat → Nat) (fuel : Nat) :
    ∀ s i, walk word fuel s i=true → Valid c s → False := by
  induction fuel with
  | zero => intro s i h; contradiction
  | succ fuel ih =>
    intro s i h hs
    let a := word i &&& 255
    let d := ((word i >>> 8) &&& 15)+1
    let p := Nat.shiftLeft (pattern d) a
    change (if a+14*d<218 then scan (walk word fuel) (fun j => word j >>> 12) 15
      (missing p s.blue) s (i+1) else false)=true at h
    by_cases bound : a+14*d<218
    · rw [if_pos bound] at h
      have hd : 0<d := by dsimp [d]; omega
      obtain ⟨j,red⟩ := forbidden_blue_clause hn hd bound
      let z := a+j.val*d
      have hz : z<218 := by
        have hmul := Nat.mul_le_mul_right d (by omega : j.val≤14)
        dsimp [z]; omega
      have hit : Bit p z := by
        apply bit_up.mpr
        exact ⟨by dsimp [z]; omega, by simpa [z] using sites d hd (by omega) j⟩
      have off : s.blue.testBit z=false := by
        cases v : s.blue.testBit z with
        | false => rfl
        | true => have b := hs.blue z hz v; rw [red] at b; contradiction
      have fresh : Bit (missing p s.blue) z := by
        change p.testBit z=true at hit
        change (Nat.xor p (Nat.land p s.blue)).testBit z=true
        rw [testBit_xor',testBit_land',off,hit]
        rfl
      exact scan_sound hn _ ih _ _ _ s _ z fresh red hs h
    · rw [if_neg bound] at h
      contradiction

theorem check24 (fuel tape : Nat) {s : Board}
    (h : walk (fun i => (tape >>> (24*i)) &&& 16777215) fuel s 0=true) : Dead s := by
  intro c hn hs
  exact walk_sound hn _ fuel s 0 h hs

#print axioms check24
end OMA.W315FirstRed.Window.Fast.Sparse
