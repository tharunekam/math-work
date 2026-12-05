module

prelude
public import PorousBands
public import LacunaryBands
import Init.RCases

@[expose] public section
namespace A154258.Porosity

private theorem collect_rows {f : Nat → Nat} (h : Doubles f) (cs : List Nat)
    (Y H W : Nat) (hW : 0 < W) (width : H ≤ 8192*W) :
    ∃ bands : List Nat, bands.length ≤ cs.length*31 ∧ ∀ c ∈ cs, ∀ i,
      Y ≤ c+f i → c+f i ≤ Y+H →
      ∃ b ∈ bands, b ≤ c+f i ∧ c+f i ≤ b+W := by
  induction cs with
  | nil => exact ⟨[],by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons c cs ih =>
    obtain ⟨xs,hx,hrow⟩ := translated_bands h c Y H W hW width
    obtain ⟨ys,hy,hrest⟩ := ih
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro a ha i hlo hhi
      rcases List.mem_cons.mp ha with rfl | hin
      · obtain ⟨b,hb,hm⟩ := hrow i hlo hhi
        exact ⟨b,List.mem_append_left _ hb,hm⟩
      · obtain ⟨b,hb,hm⟩ := hrest a hin i hlo hhi
        exact ⟨b,List.mem_append_right _ hb,hm⟩

/-- The sums of any two nondecreasing two-step doubling sequences in a
positive local window are covered by at most 372 narrow integer bands. -/
theorem sum_bands {f g : Nat → Nat} (hf : Doubles f) (hg : Doubles g)
    (Y H W : Nat) (hY : 0 < Y) (hH : H ≤ Y) (hW : 0 < W) (width : H ≤ 8192*W) :
    ∃ bands : List Nat, bands.length ≤ 372 ∧ ∀ i j,
      Y ≤ f i+g j → f i+g j ≤ Y+H →
      ∃ b ∈ bands, b ≤ f i+g j ∧ f i+g j ≤ b+W := by
  let T := (Y+1)/2
  have hT : 0 < T := by dsimp [T]; omega
  have hmax : 2*Y ≤ 2^2*T := by change 2*Y ≤ 4*T; dsimp [T]; omega
  obtain ⟨cs,hcs,hfc⟩ := dyadic_values hf T 2 hT
  obtain ⟨ds,hds,hgc⟩ := dyadic_values hg T 2 hT
  obtain ⟨xs,hxs,hx⟩ := collect_rows hg cs Y H W hW width
  obtain ⟨ys,hys,hy⟩ := collect_rows hf ds Y H W hW width
  refine ⟨xs ++ ys,?_,?_⟩
  · rw [List.length_append]
    change cs.length ≤ 6 at hcs
    change ds.length ≤ 6 at hds
    omega
  · intro i j hlo hhi
    have large : T ≤ f i ∨ T ≤ g j := by dsimp [T]; omega
    rcases large with h | h
    · obtain ⟨b,hb,hm⟩ := hx (f i) (hfc i h (Nat.le_trans (by omega) hmax)) j hlo hhi
      exact ⟨b,List.mem_append_left _ hb,hm⟩
    · have hlo' : Y ≤ g j+f i := by omega
      have hhi' : g j+f i ≤ Y+H := by omega
      obtain ⟨b,hb,hl,hu⟩ := hy (g j) (hgc j h (Nat.le_trans (by omega) hmax)) i hlo' hhi'
      exact ⟨b,List.mem_append_right _ hb,by omega,by omega⟩

/-- In each [Y,Y+H] with 4096≤H≤Y there is a closed subinterval of length
floor(H/4096) on which every complement to a permissible sum is larger
than that length. The complement is entirely unrestricted. -/
theorem large_complement_interval {f g : Nat → Nat} (hf : Doubles f) (hg : Doubles g)
    (Y H : Nat) (base : 4096 ≤ H) (locality : H ≤ Y) :
    ∃ a, Y ≤ a ∧ a+H/4096 ≤ Y+H ∧
      ∀ n, a ≤ n → n ≤ a+H/4096 → ∀ p i j, p+f i+g j=n → H/4096 < p := by
  let W := H/4096
  have hW : 0 < W := by dsimp [W]; omega
  have width : H ≤ 8192*W := by dsimp [W]; omega
  have fit : 4096*W ≤ H := by dsimp [W]; omega
  obtain ⟨bands,hlen,hbands⟩ := sum_bands hf hg Y H W (by omega) locality hW width
  have budget := Nat.mul_le_mul_right (4*W) (show bands.length+1 ≤ 373 by omega)
  let S := fun s => ∃ i j, f i+g j=s
  have covering : ∀ s, Y ≤ s → s ≤ Y+H → S s → ∃ b ∈ bands, b ≤ s ∧ s ≤ b+W := by
    intro s hlo hhi hs
    obtain ⟨i,j,rfl⟩ := hs
    exact hbands i j hlo hhi
  obtain ⟨v,hv,hend,_,large⟩ := extract_gap S Y H W bands hW
    (Nat.le_trans budget (by omega)) covering
  refine ⟨v+W,by omega,?_,?_⟩
  · change v+W+W ≤ Y+H
    omega
  · intro n hn hhi p i j he
    change n ≤ v+W+W at hhi
    exact large n hn (by omega) (f i+g j) p ⟨i,j,rfl⟩ (by omega)

end A154258.Porosity

#print axioms A154258.Porosity.sum_bands
#print axioms A154258.Porosity.large_complement_interval
