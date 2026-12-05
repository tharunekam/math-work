import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace W91.SidonProduct

/-- Every rectangle of selected incidences has a repeated row or a repeated column. -/
def RectangleFree {α β : Type*} (E : Set (α × β)) : Prop :=
  ∀ a a' b b', (a,b) ∈ E → (a,b') ∈ E → (a',b) ∈ E → (a',b') ∈ E → a = a' ∨ b = b'

/-- The four corners have equal opposite-corner sums in an additive product. -/
theorem rectangleFree_of_sidon {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    {E : Set (α × β)} (h : IsSidon E) : RectangleFree E := by
  intro a a' b b' h00 h01 h10 h11
  have he : (a,b) + (a',b') = (a,b') + (a',b) := by
    apply Prod.ext
    · rfl
    · exact add_comm b b'
  obtain h | h := h _ h00 _ h01 _ h11 _ h10 he
  · exact Or.inr (congrArg Prod.snd h.1)
  · exact Or.inl (congrArg Prod.fst h.1)

/-- A selected pattern in the product of two Sidon sets is Sidon exactly when
its incidence graph is rectangle-free. -/
theorem sidon_iff_rectangleFree {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    {A : Set α} {B : Set β} {E : Set (α × β)} (hA : IsSidon A) (hB : IsSidon B)
    (hproj : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B) : IsSidon E ↔ RectangleFree E := by
  refine ⟨rectangleFree_of_sidon, ?_⟩
  intro hrect
  rintro ⟨a,u⟩ hp ⟨b,v⟩ hq ⟨c,w⟩ hr ⟨d,z⟩ hs he
  have hx : a + c = b + d := congrArg Prod.fst he
  have hy : u + w = v + z := congrArg Prod.snd he
  have hrows := hA _ (hproj _ hp).1 _ (hproj _ hq).1 _ (hproj _ hr).1 _ (hproj _ hs).1 hx
  have hcols := hB _ (hproj _ hp).2 _ (hproj _ hq).2 _ (hproj _ hr).2 _ (hproj _ hs).2 hy
  change (a = b ∧ c = d) ∨ (a = d ∧ c = b) at hrows
  change (u = v ∧ w = z) ∨ (u = z ∧ w = v) at hcols
  rcases hrows with ⟨hab,hcd⟩ | ⟨had,hcb⟩
  · subst b
    subst d
    rcases hcols with ⟨huv,hwz⟩ | ⟨huz,hwv⟩
    · subst v
      subst z
      exact Or.inl ⟨rfl,rfl⟩
    · subst z
      subst v
      rcases hrect a c u w hp hq hs hr with hac | huw
      · subst c
        exact Or.inr ⟨rfl,rfl⟩
      · subst w
        exact Or.inl ⟨rfl,rfl⟩
  · subst d
    subst b
    rcases hcols with ⟨huv,hwz⟩ | ⟨huz,hwv⟩
    · subst v
      subst z
      rcases hrect a c u w hp hs hq hr with hac | huw
      · subst c
        exact Or.inl ⟨rfl,rfl⟩
      · subst w
        exact Or.inr ⟨rfl,rfl⟩
    · subst z
      subst v
      exact Or.inr ⟨rfl,rfl⟩

/-- Two layers of one ruler can retain at most one more mark than the source. -/
theorem two_layer_card_le {α β : Type*} {E : Set (α × β)} (hrect : RectangleFree E)
    {i j : β} (hij : i ≠ j) (A F G : Finset α) (hF : F ⊆ A) (hG : G ⊆ A)
    (hFi : ∀ x ∈ F, (x,i) ∈ E) (hGj : ∀ x ∈ G, (x,j) ∈ E) :
    F.card + G.card ≤ A.card + 1 := by
  classical
  have hinter : (F ∩ G).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hFx,hGx⟩ := Finset.mem_inter.mp hx
    obtain ⟨hFy,hGy⟩ := Finset.mem_inter.mp hy
    exact (hrect x y i j (hFi x hFx) (hGj x hGx) (hFi y hFy) (hGj y hGy)).resolve_right hij
  have hunion : (F ∪ G).card ≤ A.card := Finset.card_le_card (Finset.union_subset hF hG)
  have hcard := Finset.card_union_add_card_inter F G
  omega

/-- No nonzero horizontal difference can arise from two different pairs of points. -/
def HorizontalDistinct {G H : Type*} [AddCommGroup G] (E : Set (G × H)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E, a ≠ b → a.2 = b.2 → c.2 = d.2 →
    a.1-b.1 = c.1-d.1 → a = c ∧ b = d

theorem horizontalDistinct_of_sidon {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {E : Set (G × H)} (hE : IsSidon E) : HorizontalDistinct E := by
  intro a ha b hb c hc d hd hab hrow1 hrow2 he
  have hadd : a+d = c+b := by
    apply Prod.ext
    · change a.1+d.1 = c.1+b.1
      exact sub_eq_sub_iff_add_eq_add.mp he
    · change a.2+d.2 = c.2+b.2
      rw [hrow1, hrow2, add_comm]
  obtain h | h := hE a ha c hc d hd b hb hadd
  · exact ⟨h.1,h.2.symm⟩
  · exact False.elim (hab h.1)

/-- Sidon layer labels reduce all remaining collisions to the nonzero internal
differences of the fibers. The fibers themselves can be chosen independently. -/
theorem sidon_iff_horizontalDistinct {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {E : Set (G × H)} {B : Set H} (hB : IsSidon B) (hproj : ∀ a ∈ E, a.2 ∈ B) :
    IsSidon E ↔ HorizontalDistinct E := by
  refine ⟨horizontalDistinct_of_sidon, ?_⟩
  intro hh a ha b hb c hc d hd he
  have hsum : a.1+c.1 = b.1+d.1 := congrArg Prod.fst he
  have hlabels : a.2+c.2 = b.2+d.2 := congrArg Prod.snd he
  obtain h | h := hB _ (hproj a ha) _ (hproj b hb) _ (hproj c hc) _ (hproj d hd) hlabels
  · by_cases e : a = b
    · subst b
      exact Or.inl ⟨rfl,add_left_cancel he⟩
    · have hdif : a.1-b.1 = d.1-c.1 := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hsum)
      obtain ⟨h1,h2⟩ := hh a ha b hb d hd c hc e h.1 h.2.symm hdif
      exact Or.inr ⟨h1,h2.symm⟩
  · by_cases e : a = d
    · subst d
      exact Or.inr ⟨rfl,add_left_cancel (by simpa only [add_comm b a] using he)⟩
    · have hdif : a.1-d.1 = b.1-c.1 := sub_eq_sub_iff_add_eq_add.mpr hsum
      obtain ⟨h1,h2⟩ := hh a ha d hd b hb c hc e h.1 h.2.symm hdif
      exact Or.inl ⟨h1,h2.symm⟩

/-- Counts arbitrary finite families of nonzero horizontal ordered pairs. -/
theorem horizontal_pair_count {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    {E : Set (G × H)} (hE : IsSidon E) (P : Finset ((G × H) × (G × H)))
    (hP : ∀ p ∈ P, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ p.1.2 = p.2.2) :
    P.card ≤ Fintype.card G - 1 := by
  classical
  have h : P.card ≤ (Finset.univ.erase (0 : G)).card := by
    apply Finset.card_le_card_of_injOn (fun p : (G × H) × (G × H) => p.1.1-p.2.1)
    · intro p hp
      obtain ⟨_,_,hne,hrow⟩ := hP p hp
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro hz
      exact hne (Prod.ext (sub_eq_zero.mp hz) hrow)
    · intro p hp q hq he
      obtain ⟨ha,hb,hab,hrow1⟩ := hP p hp
      obtain ⟨hc,hd,_,hrow2⟩ := hP q hq
      obtain ⟨h1,h2⟩ := horizontalDistinct_of_sidon hE _ ha _ hb _ hc _ hd hab hrow1 hrow2 he
      exact Prod.ext h1 h2
  simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ] using h

/-- In any integer Sidon set, the intersection of two labeled fibers is bounded
by the number of possible signed lifts of their row difference. -/
theorem common_sources_le_palette {α : Type*} {S : Set ℤ} (hS : IsSidon S)
    (T : Finset α) (u v : α → ℤ) (D : Finset ℤ) (hu : Function.Injective u)
    (hpoints : ∀ x ∈ T, u x ∈ S ∧ v x ∈ S ∧ u x ≠ v x)
    (hD : ∀ x ∈ T, u x - v x ∈ D) : T.card ≤ D.card := by
  apply Finset.card_le_card_of_injOn (fun x => u x - v x) hD
  intro x hx y hy he
  change u x - v x = u y - v y at he
  obtain ⟨hux,hvx,hneq⟩ := hpoints x hx
  obtain ⟨huy,hvy,_⟩ := hpoints y hy
  have hadd : u x + v y = u y + v x := by omega
  obtain h | h := hS _ hux _ huy _ hvy _ hvx hadd
  · exact hu h.1
  · exact False.elim (hneq h.1)

/-- Two representatives in one period have at most two signed lifts of a fixed residue. -/
theorem two_difference_lifts (x M d : ℤ) (hlo : -M < x) (hhi : x < M) (h : x % M = d) :
    x = d ∨ x = d-M := by
  by_cases hp : 0 ≤ x
  · left
    rwa [Int.emod_eq_of_lt hp hhi] at h
  · right
    have hl : 0 ≤ x+M := by omega
    have hh : x+M < M := by omega
    have hs : (x+M)%M = d := by simpa using h
    rw [Int.emod_eq_of_lt hl hh] at hs
    omega

/-- Each positive same-residue difference in [1,N] uses one distinct multiple of q.
The input P may be any subfamily of increasing pairs. -/
theorem positive_multiple_pair_count {S : Set ℕ} (hS : IsSidon S) (N q : ℕ)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ 1 ≤ p.1 ∧ p.2 ≤ N ∧
      p.1 < p.2 ∧ q ∣ p.2-p.1) : P.card ≤ (N-1)/q := by
  let index := fun p : ℕ × ℕ => (p.2-p.1)/q
  have hindex (p : ℕ × ℕ) (hp : p ∈ P) :
      0 < index p ∧ index p ≤ (N-1)/q ∧ index p * q = p.2-p.1 := by
    obtain ⟨_,_,hlo,hhi,hlt,hdiv⟩ := hP p hp
    have he : index p * q = p.2-p.1 := Nat.div_mul_cancel hdiv
    have hpos : 0 < index p := by
      by_contra! hz
      have hv : index p = 0 := by omega
      rw [hv,zero_mul] at he
      omega
    exact ⟨hpos, Nat.div_le_div_right (by omega : p.2-p.1 ≤ N-1), he⟩
  have hb : P.card ≤ (Finset.range ((N-1)/q)).card := by
    apply Finset.card_le_card_of_injOn (fun p => index p - 1)
    · intro p hp
      obtain ⟨hpos,hle,_⟩ := hindex p hp
      exact Finset.mem_range.mpr (by omega)
    · intro p hp r hr he
      change index p - 1 = index r - 1 at he
      obtain ⟨hp1,hp2,_,_,hplt,_⟩ := hP p hp
      obtain ⟨hr1,hr2,_,_,hrlt,_⟩ := hP r hr
      obtain ⟨hip,_,hep⟩ := hindex p hp
      obtain ⟨hir,_,her⟩ := hindex r hr
      have hi : index p = index r := by omega
      rw [hi,her] at hep
      have hadd : p.2+r.1 = r.2+p.1 := by omega
      obtain h | h := hS _ hp2 _ hr2 _ hr1 _ hp1 hadd
      · exact Prod.ext h.2.symm h.1
      · exact False.elim ((Nat.ne_of_lt hplt) h.1.symm)
  simpa only [Finset.card_range] using hb

end W91.SidonProduct
