import ThreeBlockShadow
import ThreeDensity
import StoppingShadows

/-! Three-block quadratic and cubic missing-face obstructions for the registered
lower-skeleton extension, on the original vertex set. -/
namespace W112.ThreeBlockH1
open OMA.S_mo_364725 W112.Quantitative W112.QuadraticLower W112.StoppingFamilies
open W112.StoppingShadows (upper)
open scoped FinsetFamily
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

theorem upper_bound {m d i : ℕ} (S : Family m) (degrees : (S : Set (Face m)).Sized d)
    (many : 3*(m-d) ≤ S.card) (room : m-d+2 ≤ m) (positive : 1 ≤ m-d) (stage : i ≤ m-d) :
    (m-d+1).choose (i+1)+(m-d).choose (i+1)+(m-d-1).choose (i+1) ≤ (upper S (d+i)).card := by
  classical
  have complement : (Sᶜˢ : Set (Face m)).Sized (m-d) := by simpa using degrees.compls
  have low := W112.ThreeBlockShadow.shadow_bound (i:=i) Sᶜˢ complement (by simpa using many) room positive stage
  apply low.trans
  apply Finset.card_le_card_of_injOn (fun q : Face m => qᶜ)
  · intro q hq
    obtain ⟨u,hu,qu,diff⟩ := Finset.mem_shadow_iterate_iff_exists_sdiff.mp hq
    have orig : uᶜ∈S := Finset.mem_compls.mp hu
    have sz := degrees orig
    have usz := complement hu
    rw [Finset.card_sdiff_of_subset qu] at diff
    have leq := Finset.card_le_card qu
    have lum : u.card≤ m := by simpa using Finset.card_le_univ u
    rw [Finset.card_compl,Fintype.card_fin] at sz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,uᶜ,orig,?_⟩
    · rw [Finset.card_compl,Fintype.card_fin];omega
    · intro x hx
      exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hx (qu h))
  · intro q _ t _ eq
    simpa using congrArg (fun e : Face m => eᶜ) eq

private theorem two_sum (g : ℕ) : (g+1).choose 2+g.choose 2=g*g := by
  induction g with
  | zero => decide
  | succ g ih =>
    have a := Nat.choose_succ_succ (g+1) 1
    have b := Nat.choose_succ_succ g 1
    simp only [Nat.choose_one_right] at a b
    nlinarith

/-- Missing any (n−1)-element face forces both shadow bounds simultaneously
in a maximal acyclic extension. -/
theorem maximal_lower_counts {m n : ℕ} {Y : Family m} (hn : 3≤n) (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y) (vertices : ∀ v : Fin m,{v}∈Y)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (hole : (missing Y (n-1)).Nonempty) :
    (m-n+1)*(m-n+1)+(m-n).choose 2 ≤ (missing Y n).card ∧
    (m-n+2).choose 3 + (m-n+1).choose 3 + (m-n).choose 3 ≤ (badCofaces Y n).card := by
  classical
  obtain ⟨top,_,htop⟩ := hd.1
  have fit : n+1≤ m := by simpa [htop] using Finset.card_le_univ top
  have many := W112.ThreeDensity.count_of_maximal (p:=n-1) (by omega) (by omega) (by omega)
    hY hd ha vertices maximal hole
  let S := missing Y (n-1)
  have deg : (S : Set (Face m)).Sized (n-1) := fun _ h => (Finset.mem_filter.mp h).2.1
  have room : m-(n-1)+2 ≤ m := by omega
  have enough : 2 ≤ m-(n-1) := by omega
  have layer1 := W112.ThreeBlockH1.upper_bound (d:=n-1) (i:=1) S deg many room (by omega) (by omega)
  have layer2 := W112.ThreeBlockH1.upper_bound (d:=n-1) (i:=2) S deg many room (by omega) enough
  have sub1 : upper S (n-1+1) ⊆ missing Y n := by
    intro t ht
    obtain ⟨dt,e,he,sub⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨de,out⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,fun h =>
      out (hY.2 _ h _ (Finset.card_pos.mp (by omega)) sub)⟩
  have sub2 : upper S (n-1+2) ⊆ badCofaces Y n := by
    intro t ht
    obtain ⟨dt,e,he,sub⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨de,out⟩ := (Finset.mem_filter.mp he).2
    have pair : t \ e ∈ eᶜ.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2,by
        rw [Finset.card_sdiff_of_subset sub,dt,de];omega⟩
    have old := all_exterior_pairs_bad (by omega) hY hd ha maximal de out pair
    have same : e ∪ (t \ e) = t := by
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (h|h)
        · exact sub h
        · exact h.1
      · intro h
        by_cases he' : x∈e
        · exact Or.inl he'
        · exact Or.inr ⟨h,he'⟩
    rwa [same] at old
  have a := layer1.trans (Finset.card_le_card sub1)
  have b := layer2.trans (Finset.card_le_card sub2)
  have g : m-(n-1)=m-n+1 := by omega
  have reduced : m-n+1-1=m-n := by omega
  rw [g,two_sum,reduced] at a
  rw [g,reduced] at b
  exact ⟨a,b⟩

/-- The codimension-two skeleton can be completed if either missing ridges
fall below the quadratic bound or bad physical cofaces below the cubic bound. -/
theorem extend_lower_of_shadow_bounds {m n : ℕ} {X : Family m} (hn : 3≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) (vertices : ∀ v : Fin m,{v}∈X)
    (few : (missing X n).card < (m-n+1)*(m-n+1)+(m-n).choose 2 ∨
      (badCofaces X n).card < (m-n+2).choose 3+(m-n+1).choose 3+(m-n).choose 3) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n-1 → e∈Y := by
  classical
  let F := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra miss
  obtain ⟨r,b⟩ := maximal_lower_counts hn hY dy ay (fun v => grow (vertices v)) maximal
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩⟩
  rcases few with hr|hb
  · have inc : missing Y n ⊆ missing X n := by
      intro s hs
      obtain ⟨ds,missingY⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun h => missingY (grow h)⟩
    exact (not_le_of_gt hr) (r.trans (Finset.card_le_card inc))
  · have inc : badCofaces Y n ⊆ badCofaces X n := by
      intro t ht
      obtain ⟨dt,three⟩ := (Finset.mem_filter.mp ht).2
      have sub : W112.LocalCompletion.absent Y n t ⊆ W112.LocalCompletion.absent X n t := by
        intro s hs
        obtain ⟨ds,out,st⟩ := W112.LocalCompletion.mem_absent.mp hs
        exact W112.LocalCompletion.mem_absent.mpr ⟨ds,fun h => out (grow h),st⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,three.trans (Finset.card_le_card sub)⟩
    exact (not_le_of_gt hb) (b.trans (Finset.card_le_card inc))

end W112.ThreeBlockH1
