module
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.SixBounds

open Erdos132.Coverage.Catalogue

private def outside (a b : Nat) : Prop :=
  ∀ i : Id, a ≤ i.val → i.val < b → sites i ≠ 6

private def test (n : Nat) : Bool :=
  if h : n < 5525 then decide (sites ⟨n,h⟩ ≠ 6) else true

private theorem of_block (start size : Nat)
    (checked : (List.range size).all (fun j => test (start+j)) = true) :
    outside start (start+size) := by
  intro i lo hi
  have off : i.val-start < size := by omega
  have result := List.all_eq_true.mp checked (i.val-start) (List.mem_range.mpr off)
  have addr : start + (i.val-start) = i.val := by omega
  have valid : decide (sites i ≠ 6) = true := by
    simpa only [addr, test, dif_pos i.isLt] using result
  exact of_decide_eq_true valid

private theorem join {a b c : Nat} (left : outside a b) (right : outside b c) : outside a c := by
  intro i lo hi
  by_cases side : i.val < b
  · exact left i lo side
  · exact right i (by omega) hi

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem page0 : outside 0 16 := of_block 0 16 (by decide)
private theorem page16 : outside 16 32 := of_block 16 16 (by decide)
private theorem page32 : outside 32 48 := of_block 32 16 (by decide)
private theorem page48 : outside 48 64 := of_block 48 16 (by decide)
private theorem page64 : outside 64 80 := of_block 64 16 (by decide)
private theorem page80 : outside 80 96 := of_block 80 16 (by decide)
private theorem page96 : outside 96 112 := of_block 96 16 (by decide)
private theorem page112 : outside 112 128 := of_block 112 16 (by decide)
private theorem page128 : outside 128 144 := of_block 128 16 (by decide)
private theorem page144 : outside 144 160 := of_block 144 16 (by decide)
private theorem page160 : outside 160 176 := of_block 160 16 (by decide)
private theorem page176 : outside 176 192 := of_block 176 16 (by decide)
private theorem page192 : outside 192 208 := of_block 192 16 (by decide)
private theorem page208 : outside 208 224 := of_block 208 16 (by decide)
private theorem page224 : outside 224 240 := of_block 224 16 (by decide)
private theorem page240 : outside 240 256 := of_block 240 16 (by decide)
private theorem page256 : outside 256 272 := of_block 256 16 (by decide)
private theorem page272 : outside 272 288 := of_block 272 16 (by decide)
private theorem page288 : outside 288 304 := of_block 288 16 (by decide)
private theorem page304 : outside 304 320 := of_block 304 16 (by decide)
private theorem page320 : outside 320 336 := of_block 320 16 (by decide)
private theorem page336 : outside 336 352 := of_block 336 16 (by decide)
private theorem page352 : outside 352 368 := of_block 352 16 (by decide)
private theorem page368 : outside 368 384 := of_block 368 16 (by decide)
private theorem page384 : outside 384 400 := of_block 384 16 (by decide)
private theorem page400 : outside 400 416 := of_block 400 16 (by decide)
private theorem page416 : outside 416 432 := of_block 416 16 (by decide)
private theorem page432 : outside 432 448 := of_block 432 16 (by decide)
private theorem page448 : outside 448 464 := of_block 448 16 (by decide)
private theorem page464 : outside 464 480 := of_block 464 16 (by decide)
private theorem page480 : outside 480 496 := of_block 480 16 (by decide)
private theorem page496 : outside 496 512 := of_block 496 16 (by decide)
private theorem page512 : outside 512 524 := of_block 512 12 (by decide)
private theorem range0To32 : outside 0 32 := join page0 page16
private theorem range32To64 : outside 32 64 := join page32 page48
private theorem range64To96 : outside 64 96 := join page64 page80
private theorem range96To128 : outside 96 128 := join page96 page112
private theorem range128To160 : outside 128 160 := join page128 page144
private theorem range160To192 : outside 160 192 := join page160 page176
private theorem range192To224 : outside 192 224 := join page192 page208
private theorem range224To256 : outside 224 256 := join page224 page240
private theorem range256To288 : outside 256 288 := join page256 page272
private theorem range288To320 : outside 288 320 := join page288 page304
private theorem range320To352 : outside 320 352 := join page320 page336
private theorem range352To384 : outside 352 384 := join page352 page368
private theorem range384To416 : outside 384 416 := join page384 page400
private theorem range416To448 : outside 416 448 := join page416 page432
private theorem range448To480 : outside 448 480 := join page448 page464
private theorem range480To512 : outside 480 512 := join page480 page496
private theorem range0To64 : outside 0 64 := join range0To32 range32To64
private theorem range64To128 : outside 64 128 := join range64To96 range96To128
private theorem range128To192 : outside 128 192 := join range128To160 range160To192
private theorem range192To256 : outside 192 256 := join range192To224 range224To256
private theorem range256To320 : outside 256 320 := join range256To288 range288To320
private theorem range320To384 : outside 320 384 := join range320To352 range352To384
private theorem range384To448 : outside 384 448 := join range384To416 range416To448
private theorem range448To512 : outside 448 512 := join range448To480 range480To512
private theorem range0To128 : outside 0 128 := join range0To64 range64To128
private theorem range128To256 : outside 128 256 := join range128To192 range192To256
private theorem range256To384 : outside 256 384 := join range256To320 range320To384
private theorem range384To512 : outside 384 512 := join range384To448 range448To512
private theorem range0To256 : outside 0 256 := join range0To128 range128To256
private theorem range256To512 : outside 256 512 := join range256To384 range384To512
private theorem range0To512 : outside 0 512 := join range0To256 range256To512
private theorem range0To524 : outside 0 524 := join range0To512 page512
private theorem low : outside 0 524 := range0To524
private theorem page5470 : outside 5470 5486 := of_block 5470 16 (by decide)
private theorem page5486 : outside 5486 5502 := of_block 5486 16 (by decide)
private theorem page5502 : outside 5502 5518 := of_block 5502 16 (by decide)
private theorem page5518 : outside 5518 5525 := of_block 5518 7 (by decide)
private theorem range5470To5502 : outside 5470 5502 := join page5470 page5486
private theorem range5502To5525 : outside 5502 5525 := join page5502 page5518
private theorem range5470To5525 : outside 5470 5525 := join range5470To5502 range5502To5525
private theorem high : outside 5470 5525 := range5470To5525

/-- All six-site models lie between the first forbidden candidate and the
last retained candidate. Only the 579 entries outside this interval need evaluation. -/
theorem range_of_six (i : Id) (six : sites i = 6) : 524 ≤ i.val ∧ i.val ≤ 5469 := by
  exact ⟨Nat.le_of_not_gt (fun h => low i (Nat.zero_le _) h six),
    Nat.le_of_not_gt (fun h => high i (by omega) i.isLt six)⟩

end Erdos132.Coverage.SixBounds

#print axioms Erdos132.Coverage.SixBounds.range_of_six
