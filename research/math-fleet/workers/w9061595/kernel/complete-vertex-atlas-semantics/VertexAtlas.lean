import VertexAdmissible
import VertexTop
import ListedPerm
import CodeImages

/-! Assemble the semantic vertex induction with a catalog of checked vertex
links. Decoding an explicit relabeling preserves both the packing and point colors. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck EFL11.CodeBridge

theorem extend_valid (n : Nat) (hn : n<11) (B : State) (old : ∀ t ∈ B,t<165)
    (q : Nat) (ok : admissible n B q = true) :
    ∀ t ∈ E19Star.extend n B q, t < 165 := by
  have fits : ∀ i ∈ pairsOf q, fitsEdge n B i = true := by
    simp only [admissible,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.1
  intro t ht
  rcases List.mem_append.mp ht with prior|fresh
  · exact old t prior
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp fresh
    have il := List.mem_range.mp (List.mem_filter.mp hi).1
    have ib := fits i hi
    simp only [fitsEdge,Bool.and_eq_true,decide_eq_true_eq] at ib
    exact (star_decode ⟨n,hn⟩ ⟨i,il⟩ ib.1).1

theorem finite_vertex_atlas (row : Nat → Nat → State → Prop)
    (empty : row 0 0 [])
    (stepTable : ∀ n, n<10 → ∀ a B, row n a B → ∀ q,
      IsMatching q → admissible n B q = true → ∃ labels k, permutationOK labels = true ∧
      (∀ x : Point, n+1≤x.val → label labels x.val = x.val) ∧
      row (n+1) k (orderedImage labels (E19Star.extend n B q)))
    (lastTable : ∀ a B, row 10 a B → ∀ q, IsMatching q → admissible 10 B q = true →
      hasPalette (decodeState (E19Star.extend 10 B q)))
    (P : Family) (packed : packing P) : hasPalette P := by
  let catalog (n : Nat) (S : Family) : Prop :=
    ∃ a B, row n a B ∧ (∀ t ∈ B, t < 165) ∧ decodeState B = S
  apply palette_of_vertex_tables catalog _ _ _ P packed
  · exact ⟨0,[],empty,by simp,rfl⟩
  · intro n small S onS ok leastS prev
    obtain ⟨a,B,listed,valid,decoded⟩ := prev
    have nlt : n<11 := by omega
    have point : pointOf n = (⟨n,nlt⟩ : Point) := Fin.ext (Nat.mod_eq_of_lt nlt)
    obtain ⟨q,matchQ,qualify,recon⟩ := matching_and_extension n nlt S onS ok
      (by simpa only [point] using leastS) B valid (by simpa only [point] using decoded)
    obtain ⟨labels,k,perm,tail,rowNext⟩ := stepTable n small a B listed q matchQ qualify
    obtain ⟨p,values⟩ := permutation_exists labels perm
    have tr := decode_list_image labels p values _ (extend_valid n nlt B valid q qualify)
    refine ⟨p,fun x hx => Fin.ext ((values x).trans (tail x hx)),k,_,rowNext,tr.1,?_⟩
    simpa only [recon] using tr.2
  · intro S ok leastS prev
    obtain ⟨a,B,listed,valid,decoded⟩ := prev
    have onS : on 11 S := fun _ _ x _ => x.isLt
    have point : pointOf 10 = (10 : Point) := rfl
    obtain ⟨q,matchQ,qualify,recon⟩ := matching_and_extension 10 (by decide) S onS ok
      (by simpa only [point] using leastS) B valid (by simpa only [point] using decoded)
    simpa only [recon] using lastTable a B listed q matchQ qualify

#print axioms finite_vertex_atlas
end EFL11.Cyclic.Vertex
