import W96FieldLookup

/-! Checked affine field graph and membership tables for the Control witness. -/

namespace W96ControlRegular

open W96AffineFieldGraph W96FieldLookup
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private def inputAtBlocks : Array ℕ := #[
  46186624,
  1336748]
def inputAt : ℕ → ℕ := packedGet inputAtBlocks 7 4

private def powerAtBlocks : Array ℕ := #[
  1809,
  1]
def powerAt : ℕ → ℕ := packedGet powerAtBlocks 3 4

private def liftAtBlocks : Array ℕ := #[
  48972032,
  76]
def liftAt : ℕ → ℕ := packedGet liftAtBlocks 7 4

private def rootAtBlocks : Array ℕ := #[
  2888,
  2]
def rootAt : ℕ → ℕ := packedGet rootAtBlocks 3 4

private def regularIndexBlocks : Array ℕ := #[
  2841]
def regularIndex : ℕ → ℕ := packedGet regularIndexBlocks 3 4

private def exceptionIndexBlocks : Array ℕ := #[
  400]
def exceptionIndex : ℕ → ℕ := packedGet exceptionIndexBlocks 3 4

private def ownerAtBlocks : Array ℕ := #[
  836,
  410]
def ownerAt : ℕ → ℕ := packedGet ownerAtBlocks 3 4

def regularAt (i : ℕ) : ℕ := inputAt (regularIndex i)
def exceptionalAt (i : ℕ) : ℕ := inputAt (exceptionIndex i)

def marks : List ℕ := (List.range 7).map inputAt
def regular : List ℕ := (List.range 4).map regularAt
def exceptional : List ℕ := (List.range 3).map exceptionalAt

private def cycleStep : ℕ → Bool := stepOK 5 2 powerAt
private def regularRow : ℕ → Bool := rowOK 5 4 7 7 powerAt liftAt regularAt
private def originRow : ℕ → Bool := ownerOK 4 3 inputAt regularAt exceptionalAt ownerAt

private def rootRow : ℕ → Bool := rootOK 5 rootAt

private theorem cycleStep_0_4 : BlockTrue cycleStep 0 4 :=
  block_of_all cycleStep 0 4 (by decide +kernel)

private theorem cycleStep_all : BlockTrue cycleStep 0 4 :=
  cycleStep_0_4

private theorem rootRow_0_4 : BlockTrue rootRow 0 4 :=
  block_of_all rootRow 0 4 (by decide +kernel)

private theorem rootRow_4_5 : BlockTrue rootRow 4 5 :=
  block_of_all rootRow 4 1 (by decide +kernel)

private theorem rootRow_all : BlockTrue rootRow 0 5 :=
  (join_blocks rootRow_0_4 rootRow_4_5)

private theorem regularRow_0_4 : BlockTrue regularRow 0 4 :=
  block_of_all regularRow 0 4 (by decide +kernel)

private theorem regularRow_all : BlockTrue regularRow 0 4 :=
  regularRow_0_4

private theorem originRow_0_4 : BlockTrue originRow 0 4 :=
  block_of_all originRow 0 4 (by decide +kernel)

private theorem originRow_4_7 : BlockTrue originRow 4 7 :=
  block_of_all originRow 4 3 (by decide +kernel)

private theorem originRow_all : BlockTrue originRow 0 7 :=
  (join_blocks originRow_0_4 originRow_4_7)

theorem regular_sidon : IsSidon {x : ℕ | x ∈ regular} :=
  sidon_checked_rows (p := 5) (period := 4) (inv := 7) (shift := 7)
    (count := 4) 2 powerAt liftAt regularAt (by decide) (by decide +kernel)
    (by decide +kernel) cycleStep_all regularRow_all

theorem marks_covered {x : ℕ} (hx : x ∈ marks) : x ∈ regular ∨ x ∈ exceptional :=
  cover_of_owner inputAt regularAt exceptionalAt ownerAt originRow_all hx

def rejects : ℕ → Bool := excludes 5 4 7 7 3 powerAt rootAt liftAt

theorem rejects_regular {t : ℕ} (ht : rejects t = true) :
    ∀ x ∈ regular, ∀ y ∈ regular, t ≠ x + y := by
  obtain ⟨periodOne, powerSpec, graph, lookup⟩ :=
    decoders_checked_rows (p := 5) (period := 4) (inv := 7) (shift := 7)
      (count := 4) 2 powerAt liftAt regularAt (by decide) (by decide +kernel)
      (by decide +kernel) cycleStep_all regularRow_all
  exact excludes_sound 2 3 (by decide +kernel) periodOne powerAt rootAt liftAt powerSpec
    (roots_of_blocks rootAt rootRow_all) {x : ℕ | x ∈ regular} graph lookup ht

end W96ControlRegular
