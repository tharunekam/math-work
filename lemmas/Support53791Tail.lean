import Support53791Prune
import SupportContinuationMass
import Force8191Euler
import Support53791TailGeometry

/-! The tail estimate for a finite partition of the large ordinary primes into
supplier chains. All reciprocal weights share an arbitrary exact denominator.
No estimate for a row, family, or partition enters the hypotheses. -/
namespace Erdos1052.Support53791.Tail

open Force8191Euler (mass)
open Erdos1052.SupportContinuationMass (Halves cost_halves chain_mass)

abbrev C : Nat := 10^12

theorem cutoff_exponent : 41^7 ≤ C ∧ C < 41^8 := by decide +kernel

structure Chain where
  leaf : Nat
  later : List Nat

def Chain.vertices (c : Chain) := c.leaf :: c.later
def Chain.weight (charge : Nat → Nat) (c : Chain) := mass charge c.vertices

/-- Each next vertex is a parent of the preceding vertex with at least
double its predecessor's denominator. -/
def Grows (p : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => 2*(p-1) ≤ q-1 ∧ Grows q qs

structure Legal (Q : Nat) (charge : Nat → Nat) (c : Chain) : Prop where
  range : ∀ p ∈ c.vertices, C < p
  exactCost : ∀ p ∈ c.vertices, (p-1)*charge p = Q
  grows : Grows c.leaf c.later

private theorem halves_of_grows {p : Nat} {qs : List Nat} {Q} {charge : Nat → Nat}
    (h : Grows p qs) (range : ∀ q ∈ p::qs, C < q)
    (exactCost : ∀ q ∈ p::qs, (q-1)*charge q = Q) :
    Halves (charge p) (qs.map charge) := by
  induction qs generalizing p with
  | nil => trivial
  | cons q qs ih =>
    have rp := range p (by simp)
    refine ⟨cost_halves (by dsimp [C] at rp; omega) h.1
      (exactCost p (by simp)) (exactCost q (by simp)), ?_⟩
    exact ih h.2 (fun y hy => range y (List.mem_cons_of_mem _ hy))
      (fun y hy => exactCost y (List.mem_cons_of_mem _ hy))

theorem chain_root {Q charge c} (h : Legal Q charge c) :
    (c.leaf-1)*Chain.weight charge c ≤ 2*Q := by
  have bound := chain_mass (charge c.leaf) (c.later.map charge)
    (halves_of_grows h.grows h.range h.exactCost)
  have e := h.exactCost c.leaf (by simp [Chain.vertices])
  calc
    _ ≤ (c.leaf-1)*(2*charge c.leaf) := Nat.mul_le_mul_left _ bound
    _ = 2*((c.leaf-1)*charge c.leaf) := by ac_rfl
    _ = _ := by rw [e]

structure Pure where
  a : Nat
  chain : Chain

structure Row where
  b : Nat
  entries : List Pure

def Row.weight (charge : Nat → Nat) (r : Row) :=
  total (fun t => Chain.weight charge t.chain) r.entries

structure ValidRow (Q : Nat) (charge : Nat → Nat) (r : Row) : Prop where
  ordered : From Pure.a 1 r.entries
  pure : ∀ e ∈ r.entries, 41^r.b * 2^e.a = e.chain.leaf+1
  legal : ∀ e ∈ r.entries, Legal Q charge e.chain

private theorem pure_cap {Q charge r} (h : ValidRow Q charge r)
    (e : Pure) (he : e ∈ r.entries) :
    (41^r.b * 2^e.a)*Chain.weight charge e.chain ≤ 4*Q := by
  have root := chain_root (h.legal e he)
  have range := (h.legal e he).range e.chain.leaf (by simp [Chain.vertices])
  rw [h.pure e he]
  calc
    _ ≤ (2*(e.chain.leaf-1))*Chain.weight charge e.chain :=
      Nat.mul_le_mul_right _ (by dsimp [C] at range; omega)
    _ = 2*((e.chain.leaf-1)*Chain.weight charge e.chain) := by ac_rfl
    _ ≤ 2*(2*Q) := Nat.mul_le_mul_left _ root
    _ = _ := by omega

private theorem low_row {Q charge r} (h : ValidRow Q charge r) :
    C*Row.weight charge r ≤ 8*Q := by
  have lower (e : Pure) (he : e ∈ r.entries) : C ≤ 41^r.b*2^e.a := by
    rw [h.pure e he]
    have hh := (h.legal e he).range e.chain.leaf (by simp [Chain.vertices])
    omega
  have bound := geometric (R:=2) (by decide) h.ordered lower (pure_cap h)
  have b : C*Row.weight charge r ≤ 2*(4*Q) := by simpa [Row.weight] using bound
  omega

private theorem high_row {Q charge r} (h : ValidRow Q charge r) :
    41^r.b*Row.weight charge r ≤ 4*Q := by
  have lower (e : Pure) (he : e ∈ r.entries) : 41^r.b*2 ≤ 41^r.b*2^e.a :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) (from_mem h.ordered e he))
  have bound := geometric (R:=2) (by decide) h.ordered lower (pure_cap h)
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  simpa [Row.weight, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound

private theorem finite_sum {xs : List α} {weight : α → Nat} {d K : Nat}
    (h : ∀ x ∈ xs, d*weight x ≤ K) :
    d*total weight xs ≤ xs.length*K := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change d*(weight x+total weight xs) ≤ (xs.length+1)*K
    rw [Nat.mul_add,Nat.add_one_mul,Nat.add_comm (xs.length*K)]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

structure Charged where
  anchor : Nat
  chain : Chain

def allChains (charged : List Charged) (low high : List Row) :=
  charged.map Charged.chain ++ (low ++ high).flatMap (fun r => r.entries.map Pure.chain)

/-- Finite chain partition with actual boundary-leaf types. The small-anchor
list embeds as a sublist of the distinct small-prime list in increasing
anchor order. Low rows are ordered by b=0,...,7; high rows by b≥8. -/
structure Partition (small tail : List Nat) (Q : Nat) (charge : Nat → Nat) where
  charged : List Charged
  low : List Row
  high : List Row
  partition : tail.Perm ((allChains charged low high).flatMap Chain.vertices)
  anchors : (charged.map Charged.anchor).Sublist small
  distinctAnchors : (charged.map Charged.anchor).Nodup
  divides : ∀ e ∈ charged, e.anchor ∣ e.chain.leaf+1
  chargedLegal : ∀ e ∈ charged, Legal Q charge e.chain
  lowIndices : (low.map Row.b).Sublist (List.range 8)
  highIndices : From Row.b 8 high
  lowValid : ∀ r ∈ low, ValidRow Q charge r
  highValid : ∀ r ∈ high, ValidRow Q charge r

private theorem flatten_total (f : β → Nat) (items : α → List β) (xs : List α) :
    total f (xs.flatMap items) = total (fun x => total f (items x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, total, List.map_append, List.sum_append_nat,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem total_append (f : α → Nat) (xs ys : List α) :
    total f (xs++ys) = total f xs+total f ys := by
  simp [total]

private theorem row_flat (charge : Nat → Nat) (rs : List Row) :
    total (Chain.weight charge) (rs.flatMap (fun r => r.entries.map Pure.chain)) =
      total (Row.weight charge) rs := by
  rw [flatten_total]
  simp only [total,List.map_map,Function.comp_def]
  rfl

private theorem decompose {small tail Q charge} (p : Partition small tail Q charge) :
    mass charge tail = total (fun e => Chain.weight charge e.chain) p.charged +
      total (Row.weight charge) p.low + total (Row.weight charge) p.high := by
  calc
    _ = total charge ((allChains p.charged p.low p.high).flatMap Chain.vertices) :=
      (p.partition.map charge).sum_nat
    _ = total (Chain.weight charge) (allChains p.charged p.low p.high) :=
      flatten_total charge Chain.vertices _
    _ = _ := by
      unfold allChains
      rw [List.flatMap_append,total_append,total_append,row_flat,row_flat]
      simp only [total,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem allLegal {small tail Q charge} (p : Partition small tail Q charge)
    (c : Chain) (hc : c ∈ allChains p.charged p.low p.high) : Legal Q charge c := by
  unfold allChains at hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact p.chargedLegal e he
  · obtain ⟨r,hr,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hr with l|g
    · exact (p.lowValid r l).legal e he
    · exact (p.highValid r g).legal e he

theorem vertex_cost {small tail Q charge} (p : Partition small tail Q charge)
    {q : Nat} (hq : q ∈ tail) : C < q ∧ (q-1)*charge q = Q := by
  obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp (p.partition.mem_iff.mp hq)
  exact ⟨(allLegal p c hc).range q hq, (allLegal p c hc).exactCost q hq⟩

theorem unrounded {small tail Q charge} (p : Partition small tail Q charge) :
    mass charge tail * tailDenominator ≤ Q*tailNumerator small.length := by
  let A := total (fun e => Chain.weight charge e.chain) p.charged
  let B := total (Row.weight charge) p.low
  let D := total (Row.weight charge) p.high
  have charged (e : Charged) (he : e ∈ p.charged) : (C-1)*Chain.weight charge e.chain ≤ 2*Q := by
    have h := p.chargedLegal e he
    have r := h.range e.chain.leaf (by simp [Chain.vertices])
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.le_of_lt r) 1)) (chain_root h)
  have anchorCount : p.charged.length ≤ small.length := by simpa using p.anchors.length_le
  have ca : (C-1)*A ≤ small.length*(2*Q) := Nat.le_trans (finite_sum charged) (Nat.mul_le_mul_right _ anchorCount)
  have nl : p.low.length ≤ 8 := by simpa using p.lowIndices.length_le
  have cb : C*B ≤ 8*(8*Q) := Nat.le_trans (finite_sum (fun r h => low_row (p.lowValid r h))) (Nat.mul_le_mul_right _ nl)
  have hc (r : Row) (hr : r ∈ p.high) : 1*41^r.b*Row.weight charge r ≤ 4*Q := by
    simpa using high_row (p.highValid r hr)
  have hl (r : Row) (hr : r ∈ p.high) : 41^8 ≤ 1*41^r.b := by
    simpa using Nat.pow_le_pow_right (n:=41) (by decide) (from_mem p.highIndices r hr)
  have cd : (40*41^8)*D ≤ 41*(4*Q) := geometric (R:=41) (by decide) p.highIndices hl hc
  have split : mass charge tail = A+B+D := decompose p
  rw [split]
  unfold tailDenominator tailNumerator
  calc
    _ = ((C-1)*A)*(C*(40*41^8)) + (C*B)*((C-1)*(40*41^8)) +
        ((40*41^8)*D)*((C-1)*C) := by rw [Nat.add_mul,Nat.add_mul]; ac_rfl
    _ ≤ (small.length*(2*Q))*(C*(40*41^8)) + (8*(8*Q))*((C-1)*(40*41^8)) +
        (41*(4*Q))*((C-1)*C) := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ ca) (Nat.mul_le_mul_right _ cb)) (Nat.mul_le_mul_right _ cd)
    _ = _ := by
      have e64 : 8*(8*Q) = 64*Q := by omega
      have e164 : 41*(4*Q) = 164*Q := by omega
      rw [e64,e164]
      have distribute (k z j : Nat) :
          (small.length*(2*Q))*(k*z) + (64*Q)*(j*z) + (164*Q)*(j*k) =
          Q*(2*small.length*k*z + 64*j*z + 164*j*k) := by
        rw [Nat.mul_add,Nat.mul_add]; ac_rfl
      exact distribute C (40*41^8) (C-1)

end Erdos1052.Support53791.Tail
