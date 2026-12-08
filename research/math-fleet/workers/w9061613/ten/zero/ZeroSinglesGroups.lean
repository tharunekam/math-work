import ZeroGroups
namespace PentominoZeroEdge
def secondaryGroups : Array Group := #[⟨7,579,[11,276]⟩,⟨9,576,[542,550]⟩,⟨11,579,[312]⟩,⟨13,578,[369]⟩,⟨13,579,[253,303]⟩,⟨15,576,[546,556]⟩,⟨15,577,[481,489,498]⟩,⟨15,578,[382]⟩]
def secondary (i : Nat) := (secondaryGroups[i]?).getD ⟨0,0,[]⟩
def secondaryBlocks (a b : Nat) := (List.range 8).any fun i=>
  let g:=secondary i
  (g.near==a && g.far.contains b) || (g.near==b && g.far.contains a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_0 : groupCheck (secondary 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_1 : groupCheck (secondary 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_2 : groupCheck (secondary 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_3 : groupCheck (secondary 3)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_4 : groupCheck (secondary 4)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_5 : groupCheck (secondary 5)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_6 : groupCheck (secondary 6)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem secondary_7 : groupCheck (secondary 7)=true := by decide +kernel

theorem secondary_all (i : Fin 8) : groupCheck (secondary i.val)=true := by
  fin_cases i
  · exact secondary_0
  · exact secondary_1
  · exact secondary_2
  · exact secondary_3
  · exact secondary_4
  · exact secondary_5
  · exact secondary_6
  · exact secondary_7

theorem secondary_bounds : ∀ i : Fin 8, (secondary i.val).d≤15 := by decide +kernel

theorem extract_secondary {a b : Nat} (hit : secondaryBlocks a b=true) :
    ∃ d≤15, record d a b=true ∨ record d b a=true := by
  obtain ⟨j,bound,why⟩ := List.any_eq_true.mp hit
  let i : Fin 8 := ⟨j,List.mem_range.mp bound⟩
  refine ⟨(secondary j).d,secondary_bounds i,?_⟩
  rcases Bool.or_eq_true.mp why with f|r
  · obtain ⟨e,m⟩ := Bool.and_eq_true_iff.mp f
    have eq : (secondary j).near=a := by simpa using e
    exact Or.inl (eq ▸ member_record (secondary_all i) (by simpa using m))
  · obtain ⟨e,m⟩ := Bool.and_eq_true_iff.mp r
    have eq : (secondary j).near=b := by simpa using e
    exact Or.inr (eq ▸ member_record (secondary_all i) (by simpa using m))

end PentominoZeroEdge
#print axioms PentominoZeroEdge.extract_secondary
