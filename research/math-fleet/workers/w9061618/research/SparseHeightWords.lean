import SparseHeightTags
import ActualModulusWords

/-! A single recoding of the surviving prime labels. Each prime coordinate
has radix twice its modulus, with six extra binary places at dyadic markers. -/

namespace DenseSidon.MixedRadix.HeightTags

open ActualVolume (coords height primeLabel)

def payload (F : Coordinates) (p j : ℕ) := F.digit p j - F.q j
def radixAt (F : Coordinates) (j : ℕ) := radix (F.q j) j
def packed (F : Coordinates) (p j : ℕ) := digit (F.q j) (payload F p j) (F.height p) j
def word (F : Coordinates) (p : ℕ) := encode (radixAt F) (packed F p) (F.height p)

theorem slot_thins {h j : ℕ} (hj : h≤j) : slot h j=0 := by
  by_cases m : marker j
  · have limit : h < 2^(j+1).log2 := by change 2^(j+1).log2=j+1 at m; omega
    simp [slot,m,tag_expired limit]
  · simp [slot,m]

theorem slot_reads (h t : ℕ) : slot h (2^t-1)=tag h t := by
  have e : (2:ℕ)^t-1+1=2^t := by have hp : 0<(2:ℕ)^t := by positivity; omega
  simp [slot,marker,e,Nat.log2_two_pow]

theorem payload_lt {F : Coordinates} {p j : ℕ} (hv : F.valid p) (hq : 0<F.q j) :
    payload F p j<F.q j := by
  by_cases hh : j<F.height p
  · have x:=hv.1.1 j hh; unfold payload; omega
  · have x:=hv.1.2 j (by omega); simp [payload,x,hq]

theorem payload_restore {F : Coordinates} {p j : ℕ} (hv : F.valid p) :
    F.digit p j=payload F p j+(if j<F.height p then F.q j else 0) := by
  by_cases hh : j<F.height p
  · have x:=hv.1.1 j hh; simp only [payload,if_pos hh]; omega
  · simp [payload,hv.1.2 j (by omega),hh]

theorem packed_zero {F : Coordinates} {p j : ℕ} (hv : F.valid p) (h : F.height p≤j) :
    packed F p j=0 := by simp [packed,digit,payload,hv.1.2 j h,slot_thins h]

theorem word_padding {F : Coordinates} {p n : ℕ} (hv : F.valid p) (h : F.height p≤n) :
    encode (radixAt F) (packed F p) n=word F p :=
  stable_padding _ _ _ _ h (fun j hj => packed_zero hv hj)

theorem collision_reflects (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : ℕ}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d)
    (same : word F a+word F b=word F c+word F d) :
    F.word a+F.word b=F.word c+F.word d := by
  let n:=F.height a+F.height b+F.height c+F.height d
  have an : F.height a≤n := by dsimp [n]; omega
  have bn : F.height b≤n := by dsimp [n]; omega
  have cn : F.height c≤n := by dsimp [n]; omega
  have dn : F.height d≤n := by dsimp [n]; omega
  have bound {p r : ℕ} (hp : F.valid p) (hr : F.valid r) (j : ℕ) :
      packed F p j+packed F r j<radixAt F j :=
    packed_pair_lt (payload_lt hp (pos j)) (payload_lt hr (pos j)) _ _ _
  have padded := same
  rw [←word_padding ha an,←word_padding hb bn,←word_padding hc cn,←word_padding hd dn,
      ←encode_add,←encode_add] at padded
  have columns (j : ℕ) : packed F a j+packed F b j=packed F c j+packed F d j := by
    by_cases below : j<n
    · exact digits_unique (radixAt F) _ _ n (fun i _ => bound ha hb i)
        (fun i _ => bound hc hd i) padded j below
    · rw [packed_zero ha (by omega),packed_zero hb (by omega),
        packed_zero hc (by omega),packed_zero hd (by omega)]
  have parts (j : ℕ) := decode_pair (payload_lt ha (pos j)) (payload_lt hb (pos j))
    (payload_lt hc (pos j)) (payload_lt hd (pos j)) (columns j)
  have heights := unordered_of_tags (a:=F.height a) (b:=F.height b) (c:=F.height c) (d:=F.height d)
    (fun t => by simpa only [slot_reads] using (parts (2^t-1)).2)
  have old : (fun j => F.digit a j+F.digit b j)=(fun j => F.digit c j+F.digit d j) := by
    funext j
    have sums := (parts j).1
    rw [payload_restore ha,payload_restore hb,payload_restore hc,payload_restore hd]
    rcases heights with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> omega
  have pad {p : ℕ} (hp : F.valid p) (hn : F.height p≤n) :
      encode (fun j => 4*F.q j) (F.digit p) n=F.word p := stable_padding _ _ _ _ hn hp.1.2
  rw [←pad ha an,←pad hb bn,←pad hc cn,←pad hd dn,←encode_add,←encode_add,old]

noncomputable def taggedSet : Set ℕ := word coords '' {p | coords.survives primeLabel p}

private theorem modulus_pos (j : ℕ) : 0<coords.q j := (primeModulus_spec j).1.pos

theorem word_injective {a b : ℕ} (ha : primeLabel a) (hb : primeLabel b)
    (eq : word coords a=word coords b) : a=b := by
  have q := collision_reflects coords modulus_pos (ActualVolume.valid ha) (ActualVolume.valid ha)
    (ActualVolume.valid hb) (ActualVolume.valid hb) (by rw [eq])
  exact ActualVolume.injective_words ha hb (by omega)

theorem taggedSet_sidon : IsSidon taggedSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  have old := collision_reflects coords modulus_pos (ActualVolume.valid ha.1) (ActualVolume.valid hb.1)
    (ActualVolume.valid hc.1) (ActualVolume.valid hd.1) eq
  rcases coords.survivors_sidon primeLabel ha hb hc hd old with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact Or.inl ⟨congrArg _ (ActualVolume.injective_words ha.1 hc.1 ac),
      congrArg _ (ActualVolume.injective_words hb.1 hd.1 bd)⟩
  · exact Or.inr ⟨congrArg _ (ActualVolume.injective_words ha.1 hd.1 ad),
      congrArg _ (ActualVolume.injective_words hb.1 hc.1 bc)⟩

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.collision_reflects
#print axioms DenseSidon.MixedRadix.HeightTags.taggedSet_sidon
