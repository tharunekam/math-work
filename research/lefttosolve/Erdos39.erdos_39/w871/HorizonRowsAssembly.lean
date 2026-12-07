prelude
import FiniteRowsAssembly
import Arc123Arithmetic
import Init.Data.Fin.Lemmas
import Init.Data.List.Range
import Init.Omega
import Init.RCases

namespace Erdos39.HorizonRowsAssembly
open Arc123Arithmetic BoundedDyadicCodec
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def RowSpec (rows : Nat → List Nat) (j : Nat) : Prop :=
  (rows j).Nodup ∧ (rows j).length=quota j ∧ ∀ x ∈ rows j, 2^j≤x ∧ x<2^(j+1)

def Unique (rows : Nat → List Nat) (i k : Nat) : Prop :=
  ∀ a ∈ rows i, ∀ b ∈ rows i, ∀ d ∈ rows k, ∀ e ∈ rows k,
    a<b → d<e → b-a=e-d → i=k ∧ a=d ∧ b=e

/-- One finite set and a full quota in every one of the 124 disjoint bands. -/
def Conclusion : Prop :=
  ∃ S : List Nat, S.Nodup ∧ S.length=742200785480940 ∧
    (∀ j<124, ∃ B : List Nat, B.Nodup ∧ B.length=quota j ∧
      ∀ x ∈ B, x∈S ∧ 491*2^j≤x ∧ x<491*2^(j+1)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, a+b=d+e →
      (a=d ∧ b=e) ∨ (a=e ∧ b=d)

private def index (x : Nat) : Fin 124 := ⟨x%124,Nat.mod_lt _ (by decide)⟩
private def indices := (List.range' 0 124).map index

private theorem range_ok (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨i,_,he⟩ := List.mem_range'.mp h
    omega

private theorem indices_ok : indices.Nodup ∧ ∀ t : Fin 124, t∈indices := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (range_ok 0 124)),?_⟩
  · intro i k hi hk neq eq
    obtain ⟨i',ilt,ii⟩ := List.mem_range'.mp hi
    obtain ⟨k',klt,kk⟩ := List.mem_range'.mp hk
    have he : i%124=k%124 := congrArg Fin.val eq
    omega
  · intro t
    apply List.mem_map.mpr
    refine ⟨t.val,List.mem_range'.mpr ⟨t.val,t.isLt,by omega⟩,Fin.ext ?_⟩
    exact Nat.mod_eq_of_lt t.isLt

theorem assemble (rows : Nat → List Nat) (spec : ∀ j<124, RowSpec rows j)
    (unique : ∀ i<124, ∀ k<124, Unique rows i k) : Conclusion := by
  obtain ⟨S,nd,sz,includeRow,sidon⟩ := FiniteRowsAssembly.assemble (J:=123) (by decide)
    indices indices_ok.1 Fin.val (fun t => quota t.val) (fun t => rows t.val)
    (by intro t; omega) (fun _ _ => Fin.ext) (fun t => spec t.val t.isLt) (by
      intro i k a ha b hb d hd e he hab hde hg
      exact (unique i.val i.isLt k.val k.isLt a ha b hb d hd e he hab hde hg).2)
  have count : (indices.map (fun t => quota t.val)).sum=742200785480940 := by decide
  refine ⟨S,nd,sz.trans count,?_,sidon⟩
  intro j hj
  let t : Fin 124 := ⟨j,hj⟩
  obtain ⟨rownd,rowlen,loc⟩ := spec j hj
  have label (x : Nat) (hx : x∈rows j) : 0<x ∧ x.log2=j := by
    have hl := loc x hx
    have hp := Nat.pow_pos (n:=j) (by decide : 0<2)
    exact ⟨by omega,(Nat.log2_eq_iff (by omega)).2 hl⟩
  refine ⟨(rows j).map (encode 123),?_,by simp [rowlen],?_⟩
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
    exact ⟨includeRow t (indices_ok.2 t) x hx,by simpa only [xl] using band⟩

/-- Positive differences in the late rows exceed the entire early diameter. -/
theorem splice (early late : Nat → List Nat)
    (es : ∀ j<72, RowSpec early j) (ls : ∀ j, 72≤j → j<124 → RowSpec late j)
    (eu : ∀ i<72, ∀ k<72, Unique early i k)
    (lu : ∀ i, 72≤i → i<124 → ∀ k, 72≤k → k<124 → Unique late i k)
    (small : ∀ j<72, ∀ a ∈ early j, ∀ b ∈ early j, b-a≤old)
    (large : ∀ j, 72≤j → j<124 → ∀ a ∈ late j, ∀ b ∈ late j, a<b → old<b-a) :
    Conclusion := by
  let rows j := if j<72 then early j else late j
  apply assemble rows
  · intro j hj
    by_cases h : j<72
    · simpa only [RowSpec,rows,h,if_true] using es j h
    · simpa only [RowSpec,rows,h,if_false] using ls j (by omega) hj
  · intro i hi k hk a ha b hb d hd e he hab hde hg
    by_cases ih : i<72 <;> by_cases kh : k<72 <;>
      simp only [rows,ih,kh,if_true,if_false] at ha hb hd he
    · exact eu i ih k kh a ha b hb d hd e he hab hde hg
    · have h₁ := small i ih a ha b hb
      have h₂ := large k (by omega) hk d hd e he hde
      omega
    · have h₁ := large i (by omega) hi a ha b hb hab
      have h₂ := small k kh d hd e he
      omega
    · exact lu i (by omega) hi k (by omega) hk a ha b hb d hd e he hab hde hg

end Erdos39.HorizonRowsAssembly
