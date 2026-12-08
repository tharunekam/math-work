import SparseHeightTags
import CollisionCoordinates

/-! Exact preservation of additive quadruples for finite-height prime coordinates. -/
namespace DenseSidon.MixedRadix.HeightTags

def payload (F : Coordinates) (p j : Nat) := F.digit p j - F.q j
def radixAt (F : Coordinates) (j : Nat) := radix (F.q j) j
def packed (F : Coordinates) (p j : Nat) := digit (F.q j) (payload F p j) (F.height p) j
def word (F : Coordinates) (p : Nat) := encode (radixAt F) (packed F p) (F.height p)

theorem slot_thins {h j : Nat} (hj : h≤j) : slot h j=0 := by
  by_cases m : marker j
  · have limit : h < 2^(j+1).log2 := by change 2^(j+1).log2=j+1 at m; omega
    simp [slot,m,tag_expired limit]
  · simp [slot,m]

private theorem log2_pow (t : Nat) : ((2:Nat)^t).log2=t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have pos : 0 < (2:Nat)^t := Nat.pow_pos (by decide)
    have lower : 2 ≤ (2:Nat)^(t+1) := by rw [Nat.pow_succ]; omega
    rw [Nat.log2_def, if_pos lower, Nat.pow_succ]
    have half : 2^t * 2 / 2=2^t := by omega
    rw [half, ih]

theorem slot_reads (h t : Nat) : slot h (2^t-1)=tag h t := by
  have e : (2:Nat)^t-1+1=2^t := by have hp : 0<(2:Nat)^t := Nat.pow_pos (by decide); omega
  simp [slot,marker,e,log2_pow]

theorem payload_lt {F : Coordinates} {p j : Nat} (hv : F.valid p) (hq : 0<F.q j) :
    payload F p j<F.q j := by
  by_cases hh : j<F.height p
  · have x:=hv.1.1 j hh; unfold payload; omega
  · have x:=hv.1.2 j (by omega); simpa [payload,x] using hq

theorem payload_restore {F : Coordinates} {p j : Nat} (hv : F.valid p) :
    F.digit p j=payload F p j+(if j<F.height p then F.q j else 0) := by
  by_cases hh : j<F.height p
  · have x:=hv.1.1 j hh; simp only [payload,if_pos hh]; omega
  · simp [payload,hv.1.2 j (by omega),hh]

theorem packed_zero {F : Coordinates} {p j : Nat} (hv : F.valid p) (h : F.height p≤j) :
    packed F p j=0 := by simp [packed,digit,payload,hv.1.2 j h,slot_thins h]

theorem word_padding {F : Coordinates} {p n : Nat} (hv : F.valid p) (h : F.height p≤n) :
    encode (radixAt F) (packed F p) n=word F p :=
  stable_padding _ _ _ _ h (fun j hj => packed_zero hv hj)

theorem collision_reflects (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : Nat}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d)
    (same : word F a+word F b=word F c+word F d) :
    F.word a+F.word b=F.word c+F.word d := by
  let n:=F.height a+F.height b+F.height c+F.height d
  have an : F.height a≤n := by dsimp [n]; omega
  have bn : F.height b≤n := by dsimp [n]; omega
  have cn : F.height c≤n := by dsimp [n]; omega
  have dn : F.height d≤n := by dsimp [n]; omega
  have bound {p r : Nat} (hp : F.valid p) (hr : F.valid r) (j : Nat) :
      packed F p j+packed F r j<radixAt F j :=
    packed_pair_lt (payload_lt hp (pos j)) (payload_lt hr (pos j)) _ _ _
  have padded := same
  rw [←word_padding ha an,←word_padding hb bn,←word_padding hc cn,←word_padding hd dn,
      ←encode_add,←encode_add] at padded
  have columns (j : Nat) : packed F a j+packed F b j=packed F c j+packed F d j := by
    by_cases below : j<n
    · exact digits_unique (radixAt F) _ _ n (fun i _ => bound ha hb i)
        (fun i _ => bound hc hd i) padded j below
    · rw [packed_zero ha (by omega),packed_zero hb (by omega),
        packed_zero hc (by omega),packed_zero hd (by omega)]
  have parts (j : Nat) := decode_pair (payload_lt ha (pos j)) (payload_lt hb (pos j))
    (payload_lt hc (pos j)) (payload_lt hd (pos j)) (columns j)
  have heights := unordered_of_tags (a:=F.height a) (b:=F.height b) (c:=F.height c) (d:=F.height d)
    (fun t => by simpa only [slot_reads] using (parts (2^t-1)).2)
  have old : (fun j => F.digit a j+F.digit b j)=(fun j => F.digit c j+F.digit d j) := by
    funext j
    have sums := (parts j).1
    rw [payload_restore ha,payload_restore hb,payload_restore hc,payload_restore hd]
    rcases heights with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> omega
  have pad {p : Nat} (hp : F.valid p) (hn : F.height p≤n) :
      encode (fun j => 4*F.q j) (F.digit p) n=F.word p := stable_padding _ _ _ _ hn hp.1.2
  rw [←pad ha an,←pad hb bn,←pad hc cn,←pad hd dn,←encode_add,←encode_add,old]

theorem original_heights (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : Nat}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d)
    (same : F.word a+F.word b=F.word c+F.word d) :
    (F.height a=F.height c ∧ F.height b=F.height d) ∨
    (F.height a=F.height d ∧ F.height b=F.height c) := by
  by_cases ab : F.height b≤F.height a
  · by_cases cd : F.height d≤F.height c
    · have t:=F.collision_coordinates pos ha hb hc hd ab cd same
      exact Or.inl ⟨t.2.1,t.1⟩
    · have t:=F.collision_coordinates pos ha hb hd hc ab (by omega) (by omega)
      exact Or.inr ⟨t.2.1,t.1⟩
  · by_cases cd : F.height d≤F.height c
    · have t:=F.collision_coordinates pos hb ha hc hd (by omega) cd (by omega)
      exact Or.inr ⟨t.1,t.2.1⟩
    · have t:=F.collision_coordinates pos hb ha hd hc (by omega) (by omega) (by omega)
      exact Or.inl ⟨t.1,t.2.1⟩

theorem collision_iff (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : Nat}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d) :
    word F a+word F b=word F c+word F d ↔ F.word a+F.word b=F.word c+F.word d := by
  refine ⟨collision_reflects F pos ha hb hc hd,?_⟩
  intro same
  let n:=F.height a+F.height b+F.height c+F.height d
  have an : F.height a≤n := by dsimp [n]; omega
  have bn : F.height b≤n := by dsimp [n]; omega
  have cn : F.height c≤n := by dsimp [n]; omega
  have dn : F.height d≤n := by dsimp [n]; omega
  have pad {p : Nat} (hp : F.valid p) (hn : F.height p≤n) :
      encode (fun j => 4*F.q j) (F.digit p) n=F.word p := stable_padding _ _ _ _ hn hp.1.2
  have heights := original_heights F pos ha hb hc hd same
  rw [←pad ha an,←pad hb bn,←pad hc cn,←pad hd dn,←encode_add,←encode_add] at same
  have newdig : (fun j => packed F a j+packed F b j)=(fun j => packed F c j+packed F d j) := by
    funext j
    by_cases h : j<n
    · have old := digits_unique (fun j => 4*F.q j) _ _ n
        (fun i _ => (occupancy ha.1 hb.1 (pos i)).2.2)
        (fun i _ => (occupancy hc.1 hd.1 (pos i)).2.2) same j h
      rw [payload_restore ha,payload_restore hb,payload_restore hc,payload_restore hd] at old
      have pl : payload F a j+payload F b j=payload F c j+payload F d j := by
        rcases heights with ⟨ac,bd⟩|⟨ad,bc⟩
        · rw [ac,bd] at old; omega
        · rw [ad,bc] at old; omega
      unfold packed digit
      rcases heights with ⟨ac,bd⟩|⟨ad,bc⟩
      · rw [ac,bd]; omega
      · rw [ad,bc]; omega
    · rw [packed_zero ha (by omega),packed_zero hb (by omega),packed_zero hc (by omega),packed_zero hd (by omega)]
  rw [←word_padding ha an,←word_padding hb bn,←word_padding hc cn,←word_padding hd dn,
    ←encode_add,←encode_add,newdig]

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.collision_reflects
#print axioms DenseSidon.MixedRadix.HeightTags.collision_iff
