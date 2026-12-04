import DiagonalLocal
import PhysicalBudget

/-! Exact local vacancy counts and boundary precoverage in the opposite high squares. -/
namespace Packing33Pilot.Diagonal
open OMA.S_oeis_a214294 Packing33Pilot Packing33Pilot.Budget

def neVacancies (F : Family) : Tile :=
  board 16 \ (nePre F ∪ covered (shifted (neFamily F) 0 17))
def swVacancies (F : Family) : Tile :=
  board 16 \ (swPre F ∪ covered (shifted (swFamily F) 17 0))
def nwHoles (H : Tile) : Tile := H.filter (fun p => p.1<17 ∧ p.2<17)
def seHoles (H : Tile) : Tile := H.filter (fun p => 16≤p.1 ∧ 16≤p.2)

theorem ne_vacancies_image {F : Family} (valid : IsPacking 33 F) :
    neVacancies F = ((holes 33 F).filter NE).image (shift 0 17) := by
  ext q
  constructor
  · intro free
    have dims := mem_board.mp (Finset.mem_sdiff.mp free).1
    let p := lift 0 17 q
    have high : NE p := by dsimp [p,lift,NE]; omega
    have on : p∈board 33 := by
      apply mem_board.mpr
      dsimp [p,lift]
      constructor <;> omega
    have hole : p∈holes 33 F := (exact_ne_vacancies valid on high).mp (by
      simpa only [p,shift_lift,neVacancies] using free)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hole,high⟩,shift_lift 0 17 q⟩
  · intro hit
    obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨hole,high⟩ := Finset.mem_filter.mp member
    exact (exact_ne_vacancies valid (Finset.mem_sdiff.mp hole).1 high).mpr hole

theorem sw_vacancies_image {F : Family} (valid : IsPacking 33 F) :
    swVacancies F = ((holes 33 F).filter SW).image (shift 17 0) := by
  ext q
  constructor
  · intro free
    have dims := mem_board.mp (Finset.mem_sdiff.mp free).1
    let p := lift 17 0 q
    have high : SW p := by dsimp [p,lift,SW]; omega
    have on : p∈board 33 := by
      apply mem_board.mpr
      dsimp [p,lift]
      constructor <;> omega
    have hole : p∈holes 33 F := (exact_sw_vacancies valid on high).mp (by
      simpa only [p,shift_lift,swVacancies] using free)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hole,high⟩,shift_lift 17 0 q⟩
  · intro hit
    obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨hole,high⟩ := Finset.mem_filter.mp member
    exact (exact_sw_vacancies valid (Finset.mem_sdiff.mp hole).1 high).mpr hole

theorem ne_vacancies_card {F : Family} (valid : IsPacking 33 F) :
    (neVacancies F).card=(ofHoles (holes 33 F)).ne := by
  have card : (((holes 33 F).filter NE).image (shift 0 17)).card =
      ((holes 33 F).filter NE).card := Finset.card_image_iff.mpr (by
    intro p hp q hq eq
    exact shift_injective (Nat.zero_le _) (Finset.mem_filter.mp hp).2.2
      (Nat.zero_le _) (Finset.mem_filter.mp hq).2.2 eq)
  have same : (holes 33 F).filter NE =
      ((holes 33 F).filter (fun p => p.1<16)).filter (fun p => 16<p.2) := by
    ext p
    simp only [Finset.mem_filter,NE]
    constructor
    · rintro ⟨hp,hr,hc⟩
      exact ⟨⟨hp,hr⟩,by omega⟩
    · rintro ⟨⟨hp,hr⟩,hc⟩
      exact ⟨hp,hr,by omega⟩
  rw [ne_vacancies_image valid,card,same]
  rfl

theorem sw_vacancies_card {F : Family} (valid : IsPacking 33 F) :
    (swVacancies F).card=(ofHoles (holes 33 F)).sw := by
  have card : (((holes 33 F).filter SW).image (shift 17 0)).card =
      ((holes 33 F).filter SW).card := Finset.card_image_iff.mpr (by
    intro p hp q hq eq
    exact shift_injective (Finset.mem_filter.mp hp).2.1 (Nat.zero_le _)
      (Finset.mem_filter.mp hq).2.1 (Nat.zero_le _) eq)
  have same : (holes 33 F).filter SW =
      ((holes 33 F).filter (fun p => 16<p.1)).filter (fun p => p.2<16) := by
    ext p
    simp only [Finset.mem_filter,SW]
    constructor
    · rintro ⟨hp,hr,hc⟩
      exact ⟨⟨hp,by omega⟩,hc⟩
    · rintro ⟨⟨hp,hr⟩,hc⟩
      exact ⟨hp,by omega,hc⟩
  rw [sw_vacancies_image valid,card,same]
  rfl

theorem northwest_count (H : Tile)
    (clear : ∀ p∈H, p.1≠16 ∧ p.2≠16) :
    (nwHoles H).card=(ofHoles H).nw := by
  have same : nwHoles H =
      (H.filter (fun p => p.1<16)).filter (fun p => p.2<16) := by
    ext p
    simp only [nwHoles,Finset.mem_filter]
    constructor
    · rintro ⟨hp,hr,hc⟩
      have clean := clear p hp
      exact ⟨⟨hp,by omega⟩,by omega⟩
    · rintro ⟨⟨hp,hr⟩,hc⟩
      exact ⟨hp,by omega,by omega⟩
  rw [same]
  rfl

theorem southeast_count (H : Tile)
    (clear : ∀ p∈H, p.1≠16 ∧ p.2≠16) :
    (seHoles H).card=(ofHoles H).se := by
  have same : seHoles H =
      (H.filter (fun p => 16<p.1)).filter (fun p => 16<p.2) := by
    ext p
    simp only [seHoles,Finset.mem_filter]
    constructor
    · rintro ⟨hp,hr,hc⟩
      have clean := clear p hp
      exact ⟨⟨hp,by omega⟩,by omega⟩
    · rintro ⟨⟨hp,hr⟩,hc⟩
      exact ⟨hp,by omega,by omega⟩
  rw [same]
  rfl

theorem covered_disjoint_subfamilies {F A B : Family} (valid : IsPacking 33 F)
    (subA : A⊆F) (subB : B⊆F) (apart : Disjoint A B) :
    Disjoint (covered A) (covered B) := by
  apply Finset.disjoint_left.mpr
  intro p left right
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  have distinct : s≠t := by
    intro eq
    subst t
    exact Finset.disjoint_left.mp apart hs ht
  exact Finset.disjoint_left.mp (valid.2 (subA hs) (subB ht) distinct) ps pt

theorem low_ne_apart (F : Family) : Disjoint (lowFamily F) (neFamily F) := by
  apply Finset.disjoint_left.mpr
  intro s low high
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp high).1).2 low

theorem low_sw_apart (F : Family) : Disjoint (lowFamily F) (swFamily F) := by
  apply Finset.disjoint_left.mpr
  intro s low high
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp high).1).2 low

theorem ne_pre_apart {F : Family} (valid : IsPacking 33 F) :
    Disjoint (nePre F) (covered (shifted (neFamily F) 0 17)) := by
  apply Finset.disjoint_left.mpr
  intro q pre rem
  obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp pre
  obtain ⟨low,high⟩ := Finset.mem_filter.mp member
  have original := (shifted_coverage 0 17 16 (ne_box valid) (Nat.zero_le _) high.2).mp rem
  exact Finset.disjoint_left.mp
    (covered_disjoint_subfamilies valid (low_subset F) (ne_subset F) (low_ne_apart F)) low original

theorem sw_pre_apart {F : Family} (valid : IsPacking 33 F) :
    Disjoint (swPre F) (covered (shifted (swFamily F) 17 0)) := by
  apply Finset.disjoint_left.mpr
  intro q pre rem
  obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp pre
  obtain ⟨low,high⟩ := Finset.mem_filter.mp member
  have original := (shifted_coverage 17 0 16 (sw_box valid) high.1 (Nat.zero_le _)).mp rem
  exact Finset.disjoint_left.mp
    (covered_disjoint_subfamilies valid (low_subset F) (sw_subset F) (low_sw_apart F)) low original

theorem ne_pre_border {F : Family} (valid : IsPacking 33 F) {q : Cell} (hit : q∈nePre F) :
    q.2<2 ∨ 14≤q.1 := by
  obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨low,high⟩ := Finset.mem_filter.mp member
  have border := low_ne_border valid low
  dsimp [NE,shift] at high ⊢
  omega

theorem sw_pre_border {F : Family} (valid : IsPacking 33 F) {q : Cell} (hit : q∈swPre F) :
    q.1<2 ∨ 14≤q.2 := by
  obtain ⟨p,member,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨low,high⟩ := Finset.mem_filter.mp member
  have border := low_sw_border valid low
  dsimp [SW,shift] at high ⊢
  omega

theorem seven_diagonal_counts {F : Family} (valid : IsPacking 33 F)
    (shape : sevenShape (ofHoles (holes 33 F))) :
    (nwHoles (holes 33 F)).card=(ofHoles (holes 33 F)).nw ∧
    (seHoles (holes 33 F)).card=(ofHoles (holes 33 F)).se ∧
    (neVacancies F).card=(ofHoles (holes 33 F)).ne ∧
    (swVacancies F).card=(ofHoles (holes 33 F)).sw := by
  have clear := seven_no_cross (holes 33 F) shape
  exact ⟨northwest_count _ clear,southeast_count _ clear,
    ne_vacancies_card valid,sw_vacancies_card valid⟩

theorem q2552_counts {F : Family} (valid : IsPacking 33 F)
    (shape : sevenShape (ofHoles (holes 33 F))) (nw : (ofHoles (holes 33 F)).nw=2) :
    (nwHoles (holes 33 F)).card=2 ∧ (seHoles (holes 33 F)).card=2 ∧
    (neVacancies F).card=5 ∧ (swVacancies F).card=5 := by
  obtain ⟨a,b,c,d⟩ := seven_diagonal_counts valid shape
  obtain ⟨_,_,_,_,_,patterns⟩ := shape
  rcases patterns with p | p | p | p <;> omega

theorem q3443_counts {F : Family} (valid : IsPacking 33 F)
    (shape : sevenShape (ofHoles (holes 33 F))) (nw : (ofHoles (holes 33 F)).nw=3) :
    (nwHoles (holes 33 F)).card=3 ∧ (seHoles (holes 33 F)).card=3 ∧
    (neVacancies F).card=4 ∧ (swVacancies F).card=4 := by
  obtain ⟨a,b,c,d⟩ := seven_diagonal_counts valid shape
  obtain ⟨_,_,_,_,_,patterns⟩ := shape
  rcases patterns with p | p | p | p <;> omega

end Packing33Pilot.Diagonal
