/- Integration after UniformPartners, WordSandwichSuffix, and
AffineWordErrorSuffix. All shortest payments below are in the original units. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinWordGrowth489584

theorem scaled_word_link_bound {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p H l X Y : ℕ)
    (hp : 0 < p) (hl : 0 < l) (hY : 0 < Y) (hX : p*X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (b : ℕ) (hb : (R (p*b)).card < H) :
    ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
      (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ linkBudget l H Y := by
  classical
  let A := denomPrefix {s | p*s ∈ S} X
  let W := A.image (p*·)
  let F := A.filter (fun s => (R (p*(b+s))).card ≤ (R (p*b)).card)
  have hi : Function.Injective (p*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  have hW (z : ℕ) (hz : z ∈ W) : z ∈ S ∧ p ∣ z ∧ z ≤ p*X := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm,hcap⟩ := mem_denomPrefix.mp hs
    exact ⟨hm,⟨s,rfl⟩,Nat.mul_le_mul_left p hcap⟩
  have hinto : F.image (p*·) ⊆ rankSuccessors W R p H (p*b) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hr⟩ := Finset.mem_filter.mp hs
    apply mem_rankSuccessors ⟨b,rfl⟩ hb (Finset.mem_image_of_mem _ ha)
    simpa only [Nat.mul_add] using hr
  calc
    F.card = (F.image (p*·)).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card hinto
    _ ≤ _ := card_rankSuccessors_le hu hpos R hR p H l (p*X) Y hl hY hX hprof W hW (p*b)

/-- A single choice of finite link bounds works at every base and prefix;
its l-th power grows at most linearly in the ordinary scaled prefix cutoff. -/
theorem exists_uniform_word_links {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p H l : ℕ) (hp : 0 < p) (hl : 0 < l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H) :
    ∃ (L : ℕ → ℕ) (C : ℕ), (∀ X, (L X)^l ≤ C*(X+1)) ∧
      ∀ X b : ℕ, (R (p*b)).card < H →
        ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
          (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ L X := by
  let c := l.factorial*((l+1)*(l.factorial*H^l))
  obtain ⟨Y,C,hY,hC⟩ := exists_uniform_link_scale l p l c hl
  refine ⟨fun X => linkBudget l H (Y X),C,hC,?_⟩
  intro X b hb
  exact scaled_word_link_bound hu hpos R hR p H l X (Y X) hp hl
    (hY X).1 (hY X).2 hprof b hb

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.scaled_word_link_bound
#print axioms OMA.CoinWordCount489584.exists_uniform_word_links
