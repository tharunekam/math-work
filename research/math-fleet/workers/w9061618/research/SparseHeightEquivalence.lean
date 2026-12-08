import SparseHeightWords

/-! The recoding preserves every pair-sum relation in both directions. -/
namespace DenseSidon.MixedRadix.HeightTags

open Finset

theorem original_heights (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : ℕ}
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

theorem collision_iff (F : Coordinates) (pos : ∀ j, 0<F.q j) {a b c d : ℕ}
    (ha : F.valid a) (hb : F.valid b) (hc : F.valid c) (hd : F.valid d) :
    word F a+word F b=word F c+word F d ↔ F.word a+F.word b=F.word c+F.word d := by
  refine ⟨collision_reflects F pos ha hb hc hd,?_⟩
  intro same
  let n:=F.height a+F.height b+F.height c+F.height d
  have an : F.height a≤n := by dsimp [n]; omega
  have bn : F.height b≤n := by dsimp [n]; omega
  have cn : F.height c≤n := by dsimp [n]; omega
  have dn : F.height d≤n := by dsimp [n]; omega
  have pad {p : ℕ} (hp : F.valid p) (hn : F.height p≤n) :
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

/-- Every additive-energy quadruple survives the recoding, before or after
any deletion of labels. In particular all finite additive energies agree. -/
theorem equal_quadruples (F : Coordinates) (pos : ∀ j, 0<F.q j) (S : Finset ℕ)
    (hS : ∀ p ∈ S, F.valid p) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z =>
      word F z.1.1+word F z.1.2=word F z.2.1+word F z.2.2)) =
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z =>
      F.word z.1.1+F.word z.1.2=F.word z.2.1+F.word z.2.2)) := by
  apply Finset.filter_congr
  intro z hz
  obtain ⟨left,right⟩ := Finset.mem_product.mp hz
  obtain ⟨a,b⟩ := Finset.mem_product.mp left
  obtain ⟨c,d⟩ := Finset.mem_product.mp right
  exact collision_iff F pos (hS _ a) (hS _ b) (hS _ c) (hS _ d)

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.collision_iff
#print axioms DenseSidon.MixedRadix.HeightTags.equal_quadruples
