import W19CertificateSoundness

/-!
A kernel-checkable end-to-end witness exercising the explicit certificate
interface. There is one height-two X gap and an empty Y profile in each pair.
This is a hand-written five-event word, not a finite schedule search or an
arbitrary-length constructor theorem.
-/

namespace W19SmallEventCertificate

open W19ClockTraps W19EventModel W19GapTree

def pair : PairProfile := ⟨0, fun _ => 2, fun a => Fin.elim0 a⟩

def profiles : Profiles := ⟨pair, pair, pair⟩

def ev (o : Owner) (x y : Bool) (gap : ℕ) : Event := ⟨⟨o, x, y⟩, gap⟩

def a₀ : Event := ev .a true true 0
def b₀ : Event := ev .b false true 0
def c₀ : Event := ev .c true true 0
def b₁ : Event := ev .b true true 2
def a₁ : Event := ev .a true true 2

def word : List Event := [a₀, b₀, c₀, b₁, a₁]

private theorem clocks : CompleteClocks (terminalClocks profiles) word := by
  simp [CompleteClocks, ClockLegal, runClocks, terminalClocks, profiles, pair,
    word, a₀, b₀, c₀, b₁, a₁, ev, zeroClocks, Legal, Ready, Cuttable,
    activeAB, activeAC, activeBC, advance, bit]

private def bothLeaves (first last : Event) (side : Bool)
    (h : ∀ j, selected side (traceAt first [last] j) = true) :
    MarkedSubsequence first [last] side 1 where
  index := OrderEmbedding.ofStrictMono id (fun _ _ h => h)
  range_iff j := ⟨fun _ => h j, fun _ => ⟨j, rfl⟩⟩

private theorem bothLeaves_profile (first last : Event) (side : Bool)
    (h : ∀ j, selected side (traceAt first [last] j) = true) :
    RealizesProfile (bothLeaves first last side h) (fun _ => last.gap) := by
  intro a
  obtain rfl := Subsingleton.elim a (0 : Fin 1)
  change intervalMax (traceGaps [last]) (0 : Fin 1).castSucc (0 : Fin 1).succ = _
  rw [adjacent_intervalMax]
  rfl

private def aCert : OwnerCertificate 2 .a word 1 1 (fun _ => 2) (fun _ => 2) where
  first := a₀
  rest := [a₁]
  trace_eq := by rfl
  first_gap := rfl
  gap_bounds := by decide
  firstMarks := bothLeaves a₀ a₁ false (by decide)
  secondMarks := bothLeaves a₀ a₁ true (by decide)
  first_profile := bothLeaves_profile a₀ a₁ false (by decide)
  second_profile := bothLeaves_profile a₀ a₁ true (by decide)

private def bCert : OwnerCertificate 2 .b word 0 1 (fun a => Fin.elim0 a) (fun _ => 2) where
  first := b₀
  rest := [b₁]
  trace_eq := by rfl
  first_gap := rfl
  gap_bounds := by decide
  firstMarks := MarkedSubsequence.ofCount b₀ [b₁] false (by decide)
  secondMarks := bothLeaves b₀ b₁ true (by decide)
  first_profile := by intro a; exact Fin.elim0 a
  second_profile := bothLeaves_profile b₀ b₁ true (by decide)

private def cCert : OwnerCertificate 2 .c word 0 0
    (fun a => Fin.elim0 a) (fun a => Fin.elim0 a) where
  first := c₀
  rest := []
  trace_eq := by rfl
  first_gap := rfl
  gap_bounds := by intro a; exact Fin.elim0 a
  firstMarks := MarkedSubsequence.ofCount c₀ [] false (by decide)
  secondMarks := MarkedSubsequence.ofCount c₀ [] true (by decide)
  first_profile := by intro a; exact Fin.elim0 a
  second_profile := by intro a; exact Fin.elim0 a

def certificate : Certificate 2 profiles word := ⟨clocks, aCert, bCert, cCert⟩

theorem sound : Runs (terminalClocks profiles) zeroClocks (terminalClocks profiles) ∧
    OwnerGeometry certificate.ownerA ∧ OwnerGeometry certificate.ownerB ∧
      OwnerGeometry certificate.ownerC :=
  certificate.sound

end W19SmallEventCertificate
