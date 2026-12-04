/- SPDX-License-Identifier: Apache-2.0
The row-pattern theorem on actual retained neighborhoods, actual improving
B builder moves, and the residual scripts at their first genuine B cuts.
-/
import W19InfiniteRowPattern
import W19MixedInversionReturn
namespace W19RetainedReturnPattern
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19FinishTransfer W19ControlShape
  W19MixedInsideBC W19InfiniteRowPattern W19MixedInsidePlainWing W19MarkedCuts

/-- A right-side script segment ends at its first cut. Every Builder choice
lies on the given sequence and is strictly above the preceding floor. -/
inductive ThroughCut {B : Type} (f : ℕ→ℕ) : Script B → ℕ → Script B → ℕ → Prop where
  | cut (y : Script B) (a : ℕ) : ThroughCut f (.cut y) a y a
  | architect {s : ℕ→Script B} {a y t} (n : ℕ) (step : ThroughCut f (s n) a y t) :
      ThroughCut f (.architect s) a y t
  | builder {s : ℕ→Script B} {a y t} (n : ℕ) (fresh : a<f n) (step : ThroughCut f (s (f n)) (f n) y t) :
      ThroughCut f (.builder s) a y t

private theorem returnOn {A B} (f : ℕ→ℕ) (hf : StrictMono f) (P : Option (A×B×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (x : Script A) (must : Mandatory x) (y : Script B)
    (F : Finset (B→Prop)) (a : ℕ) (live : PairTurn f P false x y a) (rows : ∀ D∈F,Keep f D y) :
    ∃ z t,ThroughCut f y a z t ∧ PairTurn f P true x z t ∧ ∀ D∈F,Keep f D z := by
  induction y generalizing a with
  | done v => exact (mandatoryBlocksPlain f P bad inside x must (.done v) trivial a live).elim
  | cut y => exact ⟨y,a,.cut y a,live,rows⟩
  | architect s ih =>
    obtain ⟨n,h⟩ := live
    obtain ⟨z,t,path,ok,keep⟩ := ih n a h (fun D hD => rows D hD n)
    exact ⟨z,t,.architect n path,ok,keep⟩
  | builder s ih =>
    have all : ∀ᶠ i in atTop,∀ D∈F,Keep f D (s (f i)) := (eventually_all_finset F).mpr rows
    have fresh : ∀ᶠ i in atTop,a<f i := (eventually_gt_atTop a).mono fun i hi => hi.trans_le (hf.id_le i)
    obtain ⟨n,gt,good,r⟩ := (fresh.and ((rightTurnBuilder f P bad x s a live).and all)).exists
    obtain ⟨z,t,path,ok,keep⟩ := ih _ _ good r
    exact ⟨z,t,.builder n gt path,ok,keep⟩

/-- Each B column is an actual live Builder move and a first-cut return on
the same sequence. For any enumeration of retained C neighborhoods and
prescribed infinite reservoirs, their truth on the returned B scripts is
either everywhere positive or exactly the strict half-graph. -/
theorem builderReturns {A B C : Type} (f : ℕ→ℕ) (hf : StrictMono f) (P : Option (A×B×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (x : Script A) (must : Mandatory x)
    (y : ℕ→Script B) (floor : ℕ) (ab : PairTurn f P false x (.builder y) floor)
    (E : B→C→Prop) (w : ℕ→C) (I J : Set ℕ) (hi : I.Infinite) (hj : J.Infinite)
    (rows : ∀ i∈I,Keep f (fun v => E v (w i)) (.builder y)) :
    ∃ (c b : ℕ→ℕ) (z : ℕ→Script B) (t : ℕ→ℕ),InReservoirs I J c b ∧
      (∀ j,floor<f (b j) ∧ PairTurn f P false x (y (f (b j))) (f (b j)) ∧
        ThroughCut f (y (f (b j))) (f (b j)) (z j) (t j) ∧ PairTurn f P true x (z j) (t j)) ∧
      ((∀ i j,Keep f (fun v => E v (w (c i))) (z j)) ∨
       (∀ i j,Keep f (fun v => E v (w (c i))) (z j) ↔ i<j)) := by
  classical
  let a := Nat.nth (·∈I)
  let d := Nat.nth (·∈J)
  have ma : StrictMono a := Nat.nth_strictMono hi
  have md : StrictMono d := Nat.nth_strictMono hj
  have ha (i : ℕ) : a i∈I := Nat.nth_mem_of_infinite hi i
  have hd (i : ℕ) : d i∈J := Nat.nth_mem_of_infinite hj i
  let row (i : ℕ) : B→Prop := fun v => E v (w (a i))
  let F (j : ℕ) := (Finset.range (j+1)).image row
  have chooseMove (j low : ℕ) : ∃ n,low<n ∧ n∈J ∧ floor<f n ∧ PairTurn f P false x (y (f n)) (f n) ∧
      ∀ D∈F j,Keep f D (y (f n)) := by
    have all : ∀ᶠ n in atTop,∀ D∈F j,Keep f D (y (f n)) := by
      apply (eventually_all_finset _).mpr
      intro D hD
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
      exact rows _ (ha i)
    have late : ∀ᶠ n in atTop,low<n ∧ floor<f n :=
      (eventually_gt_atTop low).and ((eventually_gt_atTop floor).mono fun i ht => ht.trans_le (hf.id_le i))
    obtain ⟨m,hm⟩ := eventually_atTop.mp (late.and ((rightTurnBuilder f P bad x y floor ab).and all))
    obtain ⟨⟨gt,hf'⟩,ok,kept⟩ := hm (d m) (md.id_le m)
    exact ⟨d m,gt,hd _,hf',ok,kept⟩
  choose pick bigger member fresh live keeps using chooseMove
  let n : ℕ→ℕ := Nat.rec (pick 0 0) (fun j prev => pick (j+1) prev)
  have mn : StrictMono n := strictMono_nat_of_lt_succ (fun j => bigger (j+1) (n j))
  have info (j : ℕ) : n j∈J ∧ floor<f (n j) ∧ PairTurn f P false x (y (f (n j))) (f (n j)) ∧
      ∀ D∈F j,Keep f D (y (f (n j))) := by
    cases j with
    | zero => exact ⟨member 0 0,fresh 0 0,live 0 0,keeps 0 0⟩
    | succ i => exact ⟨member (i+1) _,fresh (i+1) _,live (i+1) _,keeps (i+1) _⟩
  have returns (j : ℕ) := returnOn f hf P bad inside x must _ (F j) _ (info j).2.2.1 (info j).2.2.2
  choose z t path win got using returns
  have prev (i : ℕ) : ∀ᶠ j in atTop,Keep f (row i) (z j) :=
    (eventually_ge_atTop i).mono fun j ij => got j _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨c,b,mc,mb,pattern⟩ := sequences (fun i j => Keep f (row i) (z j)) prev
  exact ⟨a∘c,n∘b,z∘b,t∘b,⟨ma.comp mc,mn.comp mb,fun i => ha _,fun j => (info _).1⟩,
    fun j => ⟨(info _).2.1,(info _).2.2.1,path _,win _⟩,pattern⟩
end W19RetainedReturnPattern
