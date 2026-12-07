module
prelude
public import CrossPairProgressions
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.CrossPairWindowPrice
open ListTripleBridge CrossPairProgressions

private theorem exclude_equal_remainders {P : Nat → Prop} (B : Unique P)
    {a b w stride start : Nat} (ha : P a) (hb : P b) (small : a<b)
    (close : b<a+w*stride) (pos : 0<stride)
    (full : ∀ i : Nat, i<w+2 → InTwo P (start+i*stride))
    (same : a%stride=b%stride) : False := by
  have ea := Nat.mod_add_div a stride
  have eb := Nat.mod_add_div b stride
  have order : a/stride ≤ b/stride := by
    rcases Nat.le_total (a/stride) (b/stride) with yes|no
    · exact yes
    · have bad := Nat.mul_le_mul_left stride no
      omega
  let k := b/stride-a/stride
  have quot : b/stride = a/stride+k := by dsimp only [k]; omega
  rw [quot,Nat.mul_add,←same] at eb
  have eq : b=a+k*stride := by rw [Nat.mul_comm k stride]; omega
  have positiveK : 0<k := by
    rcases Nat.eq_zero_or_pos k with z|p
    · rw [z,Nat.zero_mul,Nat.add_zero] at eq
      omega
    · exact p
  have short : k<w := by
    rcases Nat.lt_or_ge k w with yes|no
    · exact yes
    · have bad := Nat.mul_le_mul_right stride no
      omega
  exact progression_bound B ha hb positiveK pos eq (fun i hi => full i (by omega))

/-- In every physical interval of length w times the stride, the site
residue is injective when the two-sum progression has w+2 terms. -/
theorem window {P : Nat → Prop} (B : Unique P)
    (points : List Nat) (distinct : points.Nodup) {x w stride start : Nat}
    (pos : 0<stride) (sites : ∀ a∈points, P a ∧ x≤a ∧ a<x+w*stride)
    (full : ∀ i : Nat, i<w+2 → InTwo P (start+i*stride)) :
    points.length ≤ stride := by
  have nodup : (points.map (fun a => a%stride)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro a b ha hb ne same
    obtain ⟨pa,loA,hiA⟩ := sites a ha
    obtain ⟨pb,loB,hiB⟩ := sites b hb
    rcases Nat.lt_or_ge a b with less|ge
    · exact exclude_equal_remainders B pa pb less (by omega) pos full same
    · exact exclude_equal_remainders B pb pa (by omega) (by omega) pos full same.symm
  have range : (points.map (fun a => a%stride)) ⊆ List.range stride := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (Nat.mod_lt a pos)
  simpa only [List.length_map,List.length_range] using nodup.length_le_of_subset range

/-- The site of zero-based rank stride must exit the physical exclusion
window of any w+2-term pair-sum progression of that stride. -/
theorem rank_price {P : Nat → Prop} (B : Unique P)
    (a : Nat → Nat) (sites : ∀ i, P (a i))
    (strict : ∀ i j, i<j → a i<a j) {w stride start : Nat} (pos : 0<stride)
    (full : ∀ i : Nat, i<w+2 → InTwo P (start+i*stride)) :
    a 0+w*stride ≤ a stride := by
  rcases Nat.lt_or_ge (a stride) (a 0+w*stride) with bad|done
  · let points := (List.range (stride+1)).map a
    have distinct : points.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _
        (show (List.range (stride+1)).Nodup from List.nodup_range)
      intro i j _ _ ne eq
      rcases Nat.lt_or_ge i j with ij|ji
      · have h := strict i j ij
        omega
      · have h := strict j i (by omega)
        omega
    have cover (z : Nat) (hz : z∈points) : P z ∧ a 0≤z ∧ z<a 0+w*stride := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have bound := List.mem_range.mp hi
      have lo : a 0≤a i := by
        rcases Nat.eq_zero_or_pos i with e|p
        · rw [e]; exact Nat.le_refl _
        · exact Nat.le_of_lt (strict 0 i p)
      have hi' : a i≤a stride := by
        rcases Nat.lt_or_ge i stride with h|h
        · exact Nat.le_of_lt (strict i stride h)
        · have eq : i=stride := by omega
          rw [eq]; exact Nat.le_refl _
      exact ⟨sites i,lo,by omega⟩
    have clash := window B points distinct pos cover full
    simp only [points,List.length_map,List.length_range] at clash
    omega

  · exact done

end Erdos41.CrossPairWindowPrice
#print axioms Erdos41.CrossPairWindowPrice.window
#print axioms Erdos41.CrossPairWindowPrice.rank_price
