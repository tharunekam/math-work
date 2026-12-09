import E19Unordered
import E19PackedSound

namespace E19MappedFamily
open E19Certificate E19Unordered

def decoded (rows : List Nat) : Family := (rows.map decode).toFinset

/-- Unordered equivalence of integer incidence tables gives the literal
Finset-image equality consumed by the coloring certificate. The thirteenth
point is fixed as required for support twelve. -/
theorem transport {left right : List Nat} (equivalent : Equivalent 12 left right) :
    ∃ e : Point ≃ Point, e 12 = 12 ∧
      (decoded left).image (fun b => b.map e.toEmbedding) = decoded right := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := equivalent
  have gfix (v : Nat) (hv : 12 ≤ v) : g v = v := by
    exact (congrArg g (fix v hv)).symm.trans (gf v)
  have fb (v : Point) : f v.val < 13 := by
    apply Nat.lt_of_not_ge
    intro high
    have eq := (gf v.val).symm.trans (gfix _ (by omega : 12 ≤ f v.val))
    omega
  have gb (v : Point) : g v.val < 13 := by
    apply Nat.lt_of_not_ge
    intro high
    have eq := (fg v.val).symm.trans (fix _ (by omega : 12 ≤ g v.val))
    omega
  let e : Point ≃ Point := {
    toFun := fun v => ⟨f v.val,fb v⟩
    invFun := fun v => ⟨g v.val,gb v⟩
    left_inv := fun v => Fin.ext (gf v.val)
    right_inv := fun v => Fin.ext (fg v.val) }
  have image_eq {m n : Nat} (agree : sameIncidence f m n) :
      (decode m).map e.toEmbedding = decode n := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have bit : m.testBit x.val = n.testBit (e x).val := agree x.val
    constructor
    · intro belongs
      obtain ⟨z,hz,same⟩ := Finset.mem_map.mp belongs
      have zx : z = x := e.injective same
      subst z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit.symm.trans (Finset.mem_filter.mp hz).2⟩
    · intro belongs
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,bit.trans (Finset.mem_filter.mp belongs).2⟩,rfl⟩
  have mem (rows : List Nat) (a : Block) :
      a ∈ decoded rows ↔ ∃ m ∈ rows, decode m = a := by
    simp only [decoded,List.mem_toFinset,List.mem_map]
  refine ⟨e,Fin.ext (fix 12 (Nat.le_refl 12)),?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨m,hm,rfl⟩ := (mem left a).mp ha
    obtain ⟨n,hn,agree⟩ := forward m hm
    exact (mem right _).mpr ⟨n,hn,(image_eq agree).symm⟩
  · intro ht
    obtain ⟨n,hn,rfl⟩ := (mem right t).mp ht
    obtain ⟨m,hm,agree⟩ := backward n hn
    exact Finset.mem_image.mpr ⟨decode m,(mem left _).mpr ⟨m,hm,rfl⟩,image_eq agree⟩

/-- A checked row colors every family whose large masks are equivalent to
that row under the actual unordered census normalization. -/
theorem color_represented {L : Family} (source : List Nat) (row : List Nat × Nat)
    (asMasks : large L = decoded source) (covered : Equivalent 12 source row.1)
    (k : Nat) (limit : k ≤ 13) (checked : E19Packed.good k row = true)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨e,_,form⟩ := transport covered
  exact E19Packed.coloring_of_packed k limit row checked e.toEmbedding
    (by rw [asMasks]; exact form) minimum linear

end E19MappedFamily
#print axioms E19MappedFamily.transport
#print axioms E19MappedFamily.color_represented
