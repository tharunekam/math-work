import FullInheritedResiduePartition

namespace E138Regularity.Higher

/-- A partition of an actual parent interval into comparable blocks, all
on one fixed positive ordinary step. The intercepts are expressed in the
parent coordinate system. -/
structure InheritedAxisBlocks (H q L : ℕ) where
  Block : Type
  finiteBlock : Fintype Block
  start : Block → ℕ
  length : Block → ℕ
  shape : ∀ b, L ≤ length b ∧ length b < 2*L
  below : ∀ b (j : Fin (length b)), start b+q*j.val < H
  injective : Function.Injective (fun z : (b : Block) × Fin (length b) => start z.1+q*z.2.val)
  onto : ∀ t < H, ∃ z : (b : Block) × Fin (length b), start z.1+q*z.2.val=t

/-- The omitted-axis construction gives actual affine intercepts, including
every residue-class tail, as usable finite cell data. -/
noncomputable def make_inherited_axis_blocks {H q L : ℕ}
    (qp : 0 < q) (lp : 0 < L) (room : q*L ≤ H) : InheritedAxisBlocks H q L := by
  classical
  let chain (e : Fin q) := H/q+(if e.val<H%q then 1 else 0)
  have witness := full_inherited_residue_partition qp lp room
  let len := Classical.choose witness
  have data := Classical.choose_spec witness
  have shape := data.1
  have valid := data.2.1
  have inj := data.2.2.1
  have onto := data.2.2.2
  let B := (e : Fin q) × Fin (chain e/L)
  let length (b : B) := len b.1 b.2
  let start (b : B) := b.1.val+q*(b.2.val*L)
  let Old := (e : Fin q) × ((b : Fin (chain e/L)) × Fin (len e b))
  let New := (b : B) × Fin (length b)
  let encode (z : New) : Old := ⟨z.1.1,z.1.2,z.2⟩
  let decode (z : Old) : New := ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  have back (z : New) : decode (encode z)=z := by rcases z with ⟨⟨e,b⟩,j⟩; rfl
  have same (z : New) : start z.1+q*z.2.val =
      (encode z).1.val+q*((encode z).2.1.val*L+(encode z).2.2.val) := by
    dsimp only [start,encode]
    ring
  refine {
    Block := B
    finiteBlock := inferInstance
    start := start
    length := length
    shape := fun b => shape b.1 b.2
    below := fun b j => (same ⟨b,j⟩).symm ▸ valid (encode ⟨b,j⟩)
    injective := ?_
    onto := ?_ }
  · intro u v eq
    have e := inj ((same u).symm.trans (eq.trans (same v)))
    exact (back u).symm.trans ((congrArg decode e).trans (back v))
  · intro t ht
    obtain ⟨z, eq⟩ := onto t ht
    exact ⟨decode z, (same (decode z)).trans (by rcases z with ⟨e,b,j⟩; exact eq)⟩

/-- Different horizontal cells may choose different genuine steps. The
lifted cells remain disjoint and cover the entire omitted axis above
every represented original horizontal point. -/
theorem faithful_omitted_axis_extension {X I : Type*} {J : I → Type*} {H : ℕ}
    (physical : ((i : I) × J i) → X) (disjoint : Function.Injective physical)
    (q L : I → ℕ) (blocks : ∀ i, InheritedAxisBlocks H (q i) (L i)) :
    let Site := (u : (i : I) × J i) ×
      ((b : (blocks u.1).Block) × Fin ((blocks u.1).length b))
    let index := fun z : Site =>
      (physical z.1, (blocks z.1.1).start z.2.1+q z.1.1*z.2.2.val)
    Function.Injective index ∧
      ∀ x ∈ Set.range physical, ∀ t < H, ∃ z : Site, index z=(x,t) := by
  intro Site index
  constructor
  · rintro ⟨u,b⟩ ⟨v,c⟩ eq
    have same : u=v := disjoint (congrArg Prod.fst eq)
    subst v
    have tail : b=c := (blocks u.1).injective (congrArg Prod.snd eq)
    cases tail
    rfl
  · rintro _ ⟨u,rfl⟩ t ht
    obtain ⟨b, hb⟩ := (blocks u.1).onto t ht
    exact ⟨⟨u,b⟩,Prod.ext rfl hb⟩

end E138Regularity.Higher
