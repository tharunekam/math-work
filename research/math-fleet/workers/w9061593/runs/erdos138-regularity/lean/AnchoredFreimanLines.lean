import RegisteredPartialAdditivePredictor
import CommonAffineFrequencyLines

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators Pointwise
open Classical

def frequencyBitAt : (m : ℕ) → FrequencyCubeBits m → Fin m → Bool
  | 0, _ => Fin.elim0
  | m+1, z => Fin.cons z.1 (frequencyBitAt m z.2)

theorem frequency_corner_entry {G : Type*} [AddCommGroup G] (m : ℕ) (s h : Fin m → G)
    (z : FrequencyCubeBits m) (i : Fin m) :
    frequencyCubePoint m s h z i=s i+(if frequencyBitAt m z i then h i else 0) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases z with ⟨b,z⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (Fin.tail s) (Fin.tail h) z j

theorem frequency_corner_update {G : Type*} [AddCommGroup G] {m : ℕ} (s h : Fin m → G)
    (z : FrequencyCubeBits m) (i : Fin m) (a : G) :
    frequencyCubePoint m s (Function.update h i a) z =
      if frequencyBitAt m z i then Function.update (frequencyCubePoint m s h z) i (s i+a)
      else frequencyCubePoint m s h z := by
  funext j
  by_cases same : j=i
  · subst j
    cases bit : frequencyBitAt m z i <;> simp [bit,frequency_corner_entry]
  · cases bit : frequencyBitAt m z i <;> simp [bit,same,frequency_corner_entry]

theorem intrinsic_frequency_line_hom {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (B : Finset (Fin (n+1) → ZMod p)) (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) B)
    (i : Fin (n+1)) (v : Fin (n+1) → ZMod p) :
    IsAddFreimanHom 6 {h | Function.update v i h∈B} Set.univ
      (fun h => AddChar.zmodAddEquiv.symm (ξ (Function.update v i h))) := by
  classical
  let e := Equiv.swap (0:Fin (n+1)) i
  let t := Fin.tail (v ∘ e.symm)
  have orient (h : ZMod p) : frequencyCoordinate e (t,h)=Function.update v i h :=
    frequency_swap_coordinate_update v i h
  have dom : (frequencyFiber (frequencyCoordinate e) B t : Set (ZMod p))={h | Function.update v i h∈B} := by
    ext h
    simp [frequencyFiber,orient]
  have old : IsAddFreimanHom 6 (frequencyFiber (frequencyCoordinate e) B t : Set (ZMod p)) Set.univ
      (fun h => AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (t,h)))) := laws i t
  simpa only [dom,orient] using old

private theorem freiman_shift_into {G : Type*} [AddCommGroup G] {D A : Set G}
    (m : ℕ) (z : G) (hit : Set.MapsTo (fun a => z+a) D A) :
    IsAddFreimanHom m D A (fun a => z+a) := by
  have left : IsAddFreimanHom m D Set.univ (fun _ => z) := isAddFreimanHom_const (Set.mem_univ _)
  have right : IsAddFreimanHom m D Set.univ (id : G → G) := isAddFreimanHom_id (Set.subset_univ _)
  have both : IsAddFreimanHom m D Set.univ (fun a => z+a) :=
    (left.add right).superset (Set.subset_univ _)
  exact IsAddFreimanHom.subset (Set.Subset.rfl) both hit

private theorem alternate_freiman {G H : Type*} [AddCommGroup G] [AddCommGroup H] {D : Set G}
    (m q : ℕ) (F : FrequencyCubeBits m → G → H) (laws : ∀ z, IsAddFreimanHom q D Set.univ (F z)) :
    IsAddFreimanHom q D Set.univ (fun a => frequencyCubeAlternate m (fun z => F z a)) := by
  induction m with
  | zero => exact laws ()
  | succ m ih =>
    have plus := ih (fun z => F (true,z)) (fun z => laws (true,z))
    have minus := ih (fun z => F (false,z)) (fun z => laws (false,z))
    exact (plus.sub minus).superset (Set.subset_univ _)

/-- The predictor preserves *arbitrary six-term Freiman relations* in
each anchored side fiber, in addition to its three-term partial addition
law. All entries of every participating anchored cube come from B. -/
theorem anchored_frequency_freiman_lines {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (B : Finset (Fin (n+1) → ZMod p))
    (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) B)
    (s h : Fin (n+1) → ZMod p) (i : Fin (n+1)) :
    let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
    let D := {a | CompleteFrequencyCube (fun w => w∈B) s (Function.update h i a)}
    IsAddFreimanHom 6 D Set.univ (fun a => frequencyCubeValue (n+1) F s (Function.update h i a)) := by
  classical
  intro F D
  apply alternate_freiman (n+1) 6 (fun z a => F (frequencyCubePoint (n+1) s (Function.update h i a) z))
  intro z
  let v := frequencyCubePoint (n+1) s h z
  cases bit : frequencyBitAt (n+1) z i
  · have eq (a : ZMod p) : frequencyCubePoint (n+1) s (Function.update h i a) z=v := by
      rw [frequency_corner_update,bit] <;> rfl
    simp only [eq]
    exact isAddFreimanHom_const (Set.mem_univ _)
  · have eq (a : ZMod p) : frequencyCubePoint (n+1) s (Function.update h i a) z=Function.update v i (s i+a) := by
      rw [frequency_corner_update,bit] <;> rfl
    simp only [eq]
    have inDomain : Set.MapsTo (fun a => s i+a) D {z | Function.update v i z∈B} := by
      intro a ha
      have good := ha z
      rwa [eq] at good
    exact (intrinsic_frequency_line_hom ξ B laws i v).comp (freiman_shift_into 6 (s i) inDomain)

end E138Regularity.Higher
