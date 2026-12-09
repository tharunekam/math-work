import BinaryHeightPair
import CollisionCoordinates

/-! Transfer between the binary height encoding and the actual 4q digit words. -/
namespace DenseSidon.MixedRadix.BinaryHeight

def payload (F : Coordinates) (p j : Nat) := F.digit p j - F.q j
def recode (F : Coordinates) (p : Nat) := word F.q (payload F p) (F.height p)

theorem payload_valid {F : Coordinates} {p : Nat} (hp : F.valid p) :
    Valid F.q (payload F p) (F.height p) := by
  constructor
  · intro j hj
    have b:=hp.1.1 j hj
    unfold payload
    omega
  · intro j hj
    simp [payload,hp.1.2 j hj]

private theorem restore {F : Coordinates} {p : Nat} (hp : F.valid p) (j : Nat) :
    F.digit p j=payload F p j+(if j<F.height p then F.q j else 0) := by
  by_cases h : j<F.height p
  · have b:=hp.1.1 j h
    simp only [payload,if_pos h]; omega
  · simp [h,payload,hp.1.2 j (by omega)]

private theorem sorted {F : Coordinates} (pos : ∀j,0<F.q j) {a b c d : Nat}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d)
    (ab : F.height b≤F.height a) (dc : F.height d≤F.height c)
    (pb : 0<F.height b) (pd : 0<F.height d) :
    recode F a+recode F b=recode F c+recode F d ↔ F.word a+F.word b=F.word c+F.word d := by
  let n:=F.height a+F.height c
  have an : F.height a≤n := by dsimp [n]; omega
  have cn : F.height c≤n := by dsimp [n]; omega
  have bn : F.height b≤n := by omega
  have dn : F.height d≤n := by omega
  have pad {p : Nat} (hp : F.valid p) (le : F.height p≤n) :
      encode (fun j => 4*F.q j) (F.digit p) n=F.word p := stable_padding _ _ _ _ le hp.1.2
  have newform := pair_iff pos (payload_valid ha) (payload_valid hb)
    (payload_valid hc) (payload_valid hd) ab dc pb pd
  constructor
  · intro eq
    obtain ⟨ac,bd,col⟩:=newform.mp eq
    have old : (fun j => F.digit a j+F.digit b j)=(fun j => F.digit c j+F.digit d j) := by
      funext j
      have cells:=col j
      rw [restore ha j,restore hb j,restore hc j,restore hd j,ac,bd]
      omega
    rw [←pad ha an,←pad hb bn,←pad hc cn,←pad hd dn,←encode_add,←encode_add,old]
  · intro eq
    have lengths:=F.collision_coordinates pos ha hb hc hd ab dc eq
    obtain ⟨bd,ac,_⟩ := lengths
    apply newform.mpr
    refine ⟨ac,bd,?_⟩
    rw [←pad ha an,←pad hb bn,←pad hc cn,←pad hd dn,←encode_add,←encode_add] at eq
    intro j
    by_cases h : j<n
    · have col:=digits_unique (fun i=>4*F.q i) _ _ n
        (fun i _ => (occupancy ha.1 hb.1 (pos i)).2.2)
        (fun i _ => (occupancy hc.1 hd.1 (pos i)).2.2) eq j h
      change F.digit a j+F.digit b j=F.digit c j+F.digit d j at col
      rw [restore ha j,restore hb j,restore hc j,restore hd j,ac,bd] at col
      omega
    · simp [payload,ha.1.2 j (by omega),hb.1.2 j (by omega),hc.1.2 j (by omega),hd.1.2 j (by omega)]

/-- All scalar additive quadruples are preserved for any four valid positive-height labels. -/
theorem recode_iff (F : Coordinates) (pos : ∀ j,0<F.q j) {a b c d : Nat}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d)
    (pa : 0<F.height a) (pb : 0<F.height b) (pc : 0<F.height c) (pd : 0<F.height d) :
    recode F a+recode F b=recode F c+recode F d ↔ F.word a+F.word b=F.word c+F.word d := by
  by_cases ab : F.height b≤F.height a
  · by_cases dc : F.height d≤F.height c
    · exact sorted pos ha hb hc hd ab dc pb pd
    · have t:=sorted pos ha hb hd hc ab (by omega) pb pc
      simpa only [Nat.add_comm (recode F d) (recode F c),Nat.add_comm (F.word d) (F.word c)] using t
  · by_cases dc : F.height d≤F.height c
    · have t:=sorted pos hb ha hc hd (by omega) dc pa pd
      simpa only [Nat.add_comm (recode F b) (recode F a),Nat.add_comm (F.word b) (F.word a)] using t
    · have t:=sorted pos hb ha hd hc (by omega) (by omega) pa pc
      simpa only [Nat.add_comm (recode F b) (recode F a),Nat.add_comm (F.word b) (F.word a),
        Nat.add_comm (recode F d) (recode F c),Nat.add_comm (F.word d) (F.word c)] using t

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.recode_iff
