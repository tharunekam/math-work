import SharpSpanFixtures
import FiniteChains
import Reflection

/-! The typed-span lower bound for the exact Fin 16 coloring, Finset monochromatic
sets, and Finset joined chains used by the H3 reduction. -/
namespace H3CanonicalSharpness

open SharpSpanCertificates
abbrev Point := Fin 16

def restrict (g : SharpSpanCertificates.Coloring) : H3Reflection.Coloring :=
  fun a b c => g a.val b.val c.val

theorem restrict_packet {g : SharpSpanCertificates.Coloring} (h : SharpSpanCertificates.Packet g) :
    H3Reflection.Packet (restrict g) :=
  fun a b c d ab bc cd => h a.val b.val c.val d.val ab bc cd d.isLt

theorem restrict_pins {g : SharpSpanCertificates.Coloring} (h : pins g = true) :
    H3Reflection.Pins (restrict g) := by
  simpa [pins, H3Reflection.Pins, restrict, and_assoc] using h

/-- Follow the sorted finite set from its least element to its greatest element. -/
theorem sorted_path {g : SharpSpanCertificates.Coloring} {s : Bool}
    (S : Finset Point) {k : Nat} (card : S.card = k+2)
    (mono : H3Reflection.Mono (restrict g) S s) :
    let e := S.orderEmbOfFin card
    Path g s k (e ⟨0,by omega⟩).val (e ⟨k,by omega⟩).val (e ⟨k+1,by omega⟩).val := by
  let e := S.orderEmbOfFin card
  have mem (i : Fin (k+2)) : e i ∈ S := S.orderEmbOfFin_mem card i
  have walk : ∀ (i : Nat) (hi : i+1 < k+2),
      Path g s i (e ⟨0,by omega⟩).val (e ⟨i,by omega⟩).val (e ⟨i+1,hi⟩).val := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact Path.pair (e.strictMono (show (⟨0,by omega⟩ : Fin (k+2)) < ⟨1,hi⟩ from Nat.zero_lt_one))
        (e ⟨1,hi⟩).isLt
    | succ i ih =>
      intro hi
      let x : Fin (k+2) := ⟨i,by omega⟩
      let y : Fin (k+2) := ⟨i+1,by omega⟩
      let z : Fin (k+2) := ⟨i+2,hi⟩
      have xy : e x < e y := e.strictMono (show x < y from Nat.lt_succ_self i)
      have yz : e y < e z := e.strictMono (show y < z from Nat.lt_succ_self (i+1))
      exact Path.grow (ih (by omega)) yz (e z).isLt
        (mono _ (mem x) _ (mem y) _ (mem z) xy yz)
  exact walk k (by omega)

theorem endpoints_of_set {g : SharpSpanCertificates.Coloring} {s : Bool}
    (S : Finset Point) {k : Nat} (card : S.card = k+2) {lo hi : Point}
    (memLo : lo ∈ S) (memHi : hi ∈ S) (bounds : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (mono : H3Reflection.Mono (restrict g) S s) : Ends g s k lo.val hi.val := by
  let e := S.orderEmbOfFin card
  let first : Fin (k+2) := ⟨0,by omega⟩
  let last : Fin (k+2) := ⟨k+1,by omega⟩
  have surj (x : Point) (hx : x ∈ S) : ∃ j, e j = x := by
    change x ∈ Set.range (S.orderEmbOfFin card)
    rw [S.range_orderEmbOfFin card]
    exact hx
  obtain ⟨l, hl⟩ := surj lo memLo
  obtain ⟨r, hr⟩ := surj hi memHi
  have least : e first = lo := le_antisymm
    (calc e first ≤ e l := e.monotone (show first ≤ l from Nat.zero_le _)
          _ = lo := hl)
    (bounds _ (S.orderEmbOfFin_mem card first)).1
  have greatest : e last = hi := le_antisymm (bounds _ (S.orderEmbOfFin_mem card last)).2
    (calc hi = e r := hr.symm
          _ ≤ e last := e.monotone (show r ≤ last from by change r.val ≤ k+1; have := r.isLt; omega))
  have p := sorted_path S card mono
  change Path g s k (e first).val (e ⟨k,by omega⟩).val (e last).val at p
  rw [least, greatest] at p
  exact ⟨_,p⟩

theorem no_large_mono {g : SharpSpanCertificates.Coloring} {s : Bool} {k : Nat}
    (h : ∀ a b, ¬ Ends g s k a b) : ¬ H3Reflection.HasMono (restrict g) s (k+2) := by
  rintro ⟨S,card,mono⟩
  exact h _ _ ⟨_, sorted_path S card mono⟩

theorem false_five_finset {g : SharpSpanCertificates.Coloring} (q : List Nat)
    (ok : falseFive g q = true) : H3Reflection.HasMono (restrict g) false 5 := by
  match q with
  | [a,b,c,d,e] =>
    have pair := Bool.and_eq_true_iff.mp ok
    have ord : a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<16 := of_decide_eq_true pair.1
    obtain ⟨ab,bc,cd,de,e16⟩ := ord
    have col : g a b c=false ∧ g a b d=false ∧ g a b e=false ∧ g a c d=false ∧
        g a c e=false ∧ g a d e=false ∧ g b c d=false ∧ g b c e=false ∧
        g b d e=false ∧ g c d e=false := by simpa [and_assoc] using pair.2
    obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := col
    let A : Point := ⟨a,by omega⟩
    let B : Point := ⟨b,by omega⟩
    let C : Point := ⟨c,by omega⟩
    let D : Point := ⟨d,by omega⟩
    let E : Point := ⟨e,e16⟩
    have ab' : A < B := ab
    have bc' : B < C := bc
    have cd' : C < D := cd
    have de' : D < E := de
    have noAA : ¬ A < A := lt_irrefl _
    have noBA : ¬ B < A := not_lt_of_ge ab'.le
    have noBB : ¬ B < B := lt_irrefl _
    have noCA : ¬ C < A := not_lt_of_ge (ab'.trans bc').le
    have noCB : ¬ C < B := not_lt_of_ge bc'.le
    have noCC : ¬ C < C := lt_irrefl _
    have noDA : ¬ D < A := not_lt_of_ge ((ab'.trans bc').trans cd').le
    have noDB : ¬ D < B := not_lt_of_ge (bc'.trans cd').le
    have noDC : ¬ D < C := not_lt_of_ge cd'.le
    have noDD : ¬ D < D := lt_irrefl _
    have noEA : ¬ E < A := not_lt_of_ge (((ab'.trans bc').trans cd').trans de').le
    have noEB : ¬ E < B := not_lt_of_ge ((bc'.trans cd').trans de').le
    have noEC : ¬ E < C := not_lt_of_ge (cd'.trans de').le
    have noED : ¬ E < D := not_lt_of_ge de'.le
    have noEE : ¬ E < E := lt_irrefl _
    refine ⟨{A,B,C,D,E}, ?_, ?_⟩
    · simp [Finset.card_insert_of_notMem, ab'.ne, (ab'.trans bc').ne,
        ((ab'.trans bc').trans cd').ne, (((ab'.trans bc').trans cd').trans de').ne,
        bc'.ne, (bc'.trans cd').ne, ((bc'.trans cd').trans de').ne, cd'.ne,
        (cd'.trans de').ne, de'.ne]
    · intro x hx y hy z hz xy yz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
        rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | assumption | contradiction
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
    simp [falseFive] at ok

theorem joined_to_paths {g : SharpSpanCertificates.Coloring}
    (hp : H3Reflection.Packet (restrict g)) {lo hi : Point} {f t : Nat}
    (hj : H3Reflection.JoinedAt (restrict g) lo hi (f+2) (t+2)) :
    Ends g false f lo.val hi.val ∧ Ends g true t lo.val hi.val := by
  obtain ⟨A,B,_,la,lb,ha,hb,bounds,chainA,chainB,cardA,cardB⟩ := hj
  have monoA := (OrderedFiniteChains.chain_iff_mono hp A false).mp chainA
  have monoB := (OrderedFiniteChains.chain_iff_mono hp B true).mp chainB
  exact ⟨endpoints_of_set A cardA la ha (fun x hx => bounds x (Finset.mem_union_left B hx)) monoA,
    endpoints_of_set B cardB lb hb (fun x hx => bounds x (Finset.mem_union_right A hx)) monoB⟩

/-- Sufficiency with all original H3 hypotheses, including existence of a false five-set. -/
def CanonicalSufficient (S : Nat → Kind → Prop) : Prop :=
  ∀ g : H3Reflection.Coloring, H3Reflection.Packet g → ¬ H3Reflection.HasMono g true 5 →
    H3Reflection.HasMono g false 5 → ¬ H3Reflection.HasMono g false 6 → H3Reflection.Pins g →
    (∃ lo hi, H3Reflection.JoinedAt g lo hi 4 4 ∧ S (hi.val-lo.val) .fourFour) ∨
    (∃ lo hi, H3Reflection.JoinedAt g lo hi 5 3 ∧ S (hi.val-lo.val) .fiveThree)

theorem transfers {S : Nat → Kind → Prop} (hs : CanonicalSufficient S) :
    SharpSpanCertificates.Sufficient S := by
  intro g hg
  obtain ⟨hp,hu,no5,no6,q,hq⟩ := hg
  have packet := restrict_packet hp
  rcases hs (restrict g) packet (no_large_mono no5) (false_five_finset q hq)
      (no_large_mono no6) (restrict_pins hu) with h | h
  · obtain ⟨lo,hi,joined,allowed⟩ := h
    exact ⟨_,.fourFour,⟨lo.val,hi.val,rfl,joined_to_paths (f:=2) (t:=2) packet joined⟩,allowed⟩
  · obtain ⟨lo,hi,joined,allowed⟩ := h
    exact ⟨_,.fiveThree,⟨lo.val,hi.val,rfl,joined_to_paths (f:=3) (t:=1) packet joined⟩,allowed⟩

theorem all_fifteen_necessary (S : Nat → Kind → Prop) (hs : CanonicalSufficient S) :
    (∀ n, 5 ≤ n → n ≤ 11 → S n .fourFour ∧ S n .fiveThree) ∧ S 12 .fiveThree :=
  SharpSpanCertificates.all_fifteen_necessary S (transfers hs)

end H3CanonicalSharpness
