import InnerSectorSearch
import SeventeenSelection
namespace PentominoSeventeen.Inner
open Local

structure Legal (S : Shape) : Prop where
  tiles : ∀ t : Tile S, dTile t∈moves S.a S.b S.count
  monomers : ∀ (p : Position S) (i : Fin S.count),
    (2≤i.val ∨ (p.1.val<9 ∧ p.2.val<9)) → dHole S p i∈moves S.a S.b S.count
  skips : ∀ j : Fin 4, dSkip S j∈moves S.a S.b S.count

structure Facts (S : Shape) : Prop where
  localFacts : Local.Facts S
  legal : Legal S
  four : (Box.optional S.a S.b).length=4

def Designated {S : Shape} {full : Nat} (D : Data S full) : Prop :=
  ∀ i : Fin S.count, i.val<2 → (D.positions i).1.val<9 ∧ (D.positions i).2.val<9

theorem permitted {S : Shape} {full : Nat} (laws : Legal S) (D : Data S full)
    (inside : Designated D) (i : Index S) : mask D i∈moves S.a S.b S.count := by
  cases i with
  | skip j => exact laws.skips j
  | physical u =>
    cases u with
    | inl tile => exact laws.tiles tile
    | inr j =>
      apply laws.monomers
      by_cases low : j.val<2
      · exact Or.inr (inside j low)
      · exact Or.inl (by omega)

/-- Any accepted finite search predicate on the two frontiers applies to
the physical mask, provided the first two labels lie inside the 9-square. -/
theorem physical_test {S : Shape} {full fuel : Nat} (facts : Facts S)
    (D : Data S full) (inside : Designated D)
    (core : ∀ p<area S,p/(S.b+2)<S.a → p%(S.b+2)<S.b → full.testBit p=true)
    (judge : Nat→Nat→Bool) (certificate : verify S.a S.b S.count fuel judge=true) :
    judge (Box.horizontal S.a S.b full) (Box.vertical S.a S.b full)=true := by
  let model := selection facts.localFacts D core
  have selected {q : Nat} (h : model.chosen q) : q∈moves S.a S.b S.count := by
    change ∃ i, active D i ∧ mask D i=q at h
    obtain ⟨i,_,rfl⟩ := h
    exact permitted facts.legal D inside i
  have cover (p : Nat) (need : (Box.required S.a S.b S.count).testBit p=true) :
      ∃ q∈ways S.a S.b S.count p,model.chosen q ∧ q.testBit p=true := by
    obtain ⟨q,_,hq,hit⟩ := model.covers p need
    have b := bit_bound facts.localFacts.top need
    have limit : p<Box.size S.a S.b S.count := by
      simpa only [Box.size,facts.four,Local.area] using b
    exact ⟨q,ways_member limit need (selected hq) hit,hq,hit⟩
  have result := Automatic.sound (Box.required S.a S.b S.count) (Automatic.points S.a S.b S.count)
    (ways S.a S.b S.count) (fun m=>judge (Box.horizontal S.a S.b m) (Box.vertical S.a S.b m))
    model.chosen (foot D) fuel model.footprint cover model.touches model.separate certificate
  obtain ⟨h,v⟩ := Edges.projected (a:=S.a) (b:=S.b) (by have b:=S.rows; omega)
    (by have b:=S.columns; omega) (fun _ low=>foot_bit facts.localFacts D low)
  change judge (Box.horizontal S.a S.b (foot D)) (Box.vertical S.a S.b (foot D))=true at result
  rwa [h,v] at result

end PentominoSeventeen.Inner
#print axioms PentominoSeventeen.Inner.physical_test
