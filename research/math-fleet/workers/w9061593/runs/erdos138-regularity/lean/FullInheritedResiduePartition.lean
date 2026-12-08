import FullCyclicGridPartition
import OriginalCyclicGridBasics

namespace E138Regularity.Higher

private theorem index_in_residue_chain {H q e k : ℕ} (qp : 0 < q) (er : e < q) :
    e+q*k<H ↔ k < H/q+(if e<H%q then 1 else 0) := by
  have de := Nat.mod_add_div H q
  have rem := Nat.mod_lt H qp
  rcases lt_trichotomy k (H/q) with small | same | big
  · have mult := Nat.mul_le_mul_left q small
    rw [Nat.mul_succ] at mult
    split_ifs <;> omega
  · subst k
    split_ifs <;> omega
  · have mult := Nat.mul_le_mul_left q big
    rw [Nat.mul_succ] at mult
    split_ifs <;> omega

/-- Partition an inherited ordinary interval along a prescribed new
positive step q. When qL fits, every residue class splits into blocks
with lengths in [L,2L), including its tail. The pairs of cell indices and
true offsets represent every site exactly once. This supplies the
omitted coordinate when extending a lower-dimensional cover. -/
theorem full_inherited_residue_partition {H q L : ℕ}
    (qp : 0 < q) (lp : 0 < L) (room : q*L ≤ H) :
    let chain := fun e : Fin q => H/q + (if e.val < H%q then 1 else 0)
    ∃ len : (e : Fin q) → Fin (chain e/L) → ℕ,
      (∀ e b, L ≤ len e b ∧ len e b < 2*L) ∧
      let Point := (e : Fin q) × ((b : Fin (chain e/L)) × Fin (len e b))
      let place := fun z : Point => z.1.val+q*(z.2.1.val*L+z.2.2.val)
      (∀ z, place z < H) ∧ Function.Injective place ∧ ∀ t < H, ∃ z, place z=t := by
  intro chain
  have base : L ≤ H/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa only [Nat.mul_comm L] using room)
  have enough (e : Fin q) : L ≤ chain e := base.trans (Nat.le_add_right _ _)
  choose len size inj onto using fun e : Fin q => full_ordinary_grid_partition (chain e) L lp (enough e)
  refine ⟨len, fun e b => ⟨(size e b).1,(size e b).2.1⟩, ?_⟩
  intro Point place
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have bound := (Nat.add_lt_add_left z.2.2.isLt (z.2.1.val*L)).trans_le (size z.1 z.2.1).2.2
    exact (index_in_residue_chain qp z.1.isLt).mpr bound
  · rintro ⟨e,u⟩ ⟨d,v⟩ equal
    change e.val+q*(u.1.val*L+u.2.val)=d.val+q*(v.1.val*L+v.2.val) at equal
    have rearranged : (u.1.val*L+u.2.val)*q+e.val=(v.1.val*L+v.2.val)*q+d.val := by
      simpa only [Nat.mul_comm q,Nat.add_comm e.val,Nat.add_comm d.val] using equal
    obtain ⟨k, r⟩ := short_grid_index_unique q _ _ _ _ e.isLt d.isLt rearranged
    have same : e=d := Fin.ext r
    subst d
    have uv : u=v := inj e k
    cases uv
    rfl
  · intro t small
    let e : Fin q := ⟨t%q, Nat.mod_lt t qp⟩
    have recover : e.val+q*(t/q)=t := Nat.mod_add_div t q
    have inside : t/q < chain e := (index_in_residue_chain qp e.isLt).mp (recover.symm ▸ small)
    obtain ⟨u, eu⟩ := onto e (t/q) inside
    refine ⟨⟨e,u⟩, ?_⟩
    change e.val+q*(u.1.val*L+u.2.val)=t
    rw [eu,recover]

end E138Regularity.Higher
