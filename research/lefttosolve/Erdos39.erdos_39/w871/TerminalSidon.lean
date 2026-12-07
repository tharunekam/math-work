prelude
import FiniteRowsAssembly
import TerminalRows
import Init.Omega

namespace Erdos39.TerminalSidon
open Arc123Arithmetic BoundedDyadicCodec

def indices : List (Fin 25) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

/-- All 25 terminal dyadic rows form a single finite Sidon set after
encoding, with the exact sum of the quotas. -/
theorem exists_sidon_in_bands :
    ∃ S : List Nat, S.Nodup ∧ S.length=741998380483317 ∧
      (∀ t : Fin 25, ∃ B : List Nat, B.Nodup ∧ B.length=quota (123-t.val) ∧
        ∀ x ∈ B, x∈S ∧ 491*2^(123-t.val)≤x ∧ x<491*2^(123-t.val+1)) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, a+b=d+e →
        (a=d ∧ b=e) ∨ (a=e ∧ b=d) := by
  obtain ⟨rows,spec,_,gaps⟩ := TerminalRows.exists_rows
  let tag (t : Fin 25) := 123-t.val
  have inj (i k : Fin 25) (h : tag i=tag k) : i=k := by
    apply Fin.ext
    change 123-i.val=123-k.val at h
    omega
  obtain ⟨S,nd,sz,includeRow,sidon⟩ := FiniteRowsAssembly.assemble (J:=123) (by decide)
    indices (by decide) tag (fun t => quota (123-t.val)) rows (by intro i; unfold tag; omega)
    inj spec (by
      intro i k a ha b hb d hd e he hab hde hg
      exact (gaps i k a ha b hb d hd e he hab hde hg).2)
  have count : (indices.map (fun t => quota (123-t.val))).sum=741998380483317 := by decide
  refine ⟨S,nd,sz.trans count,?_,sidon⟩
  intro t
  obtain ⟨rownd,rowlen,loc⟩ := spec t
  have tid : ∀ u : Fin 25, u∈indices := by decide
  have label (x : Nat) (hx : x∈rows t) : 0<x ∧ x.log2=123-t.val := by
    have hl := loc x hx
    have hp := Nat.pow_pos (n:=123-t.val) (by decide : 0<2)
    exact ⟨by omega,(Nat.log2_eq_iff (by omega)).2 hl⟩
  refine ⟨(rows t).map (encode 123),?_,by simp [rowlen],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ rownd
    intro x y hx hy neq eq
    obtain ⟨xp,xl⟩ := label x hx
    obtain ⟨yp,yl⟩ := label y hy
    exact neq (Horizon123Encoding.encode_injective (by decide) xp yp (by omega) (by omega) eq)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨xp,xl⟩ := label x hx
    have band := Horizon123Encoding.coded_band xp (show x.log2≤123 by omega)
    exact ⟨includeRow t (tid t) x hx,by simpa only [xl] using band⟩

end Erdos39.TerminalSidon
