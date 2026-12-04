/- SPDX-License-Identifier: Apache-2.0
Exact serialization of a strictly sorted pair of finite four-level streams.
The same vertex can be used against every possible opponent.
-/
import W19SortedTimeline
import W19FirstRunGraph
namespace W19GraphSampling
open W19SortedTimeline W19FirstRunGraph
abbrev E := Event (Fin 4)
def out (e : E) := if e.side then 4+e.val.val else e.val.val

theorem pair_sample (x y : Vertex) (es : List E) (m : ℕ)
    (hs : (es.map Event.time).Pairwise (· < ·)) (hm : ∀ e ∈ es, e.time < m)
    (hx : x.leaf = look (sideList false es)) (hy : y.leaf = look (sideList true es)) :
    pairWord x y m = es.map out := by
  apply sample_sorted es m hs hm out
  · intro e he
    rw [hx,hy,sample_at es hs.nodup e he false,sample_at es hs.nodup e he true]
    cases h : e.side <;> simp [h,out,emit]
  · intro t ht
    rw [hx,hy,absent false es t ht,absent true es t ht]
    rfl

theorem bounded (es : List E) : ∃ n, ∀ e ∈ es, e.time < n := by
  induction es with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (u.time+1) n,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · omega
    · have := hn e h; omega

theorem arc_of_schedule (x y : Vertex) (es : List E)
    (hs : (es.map Event.time).Pairwise (· < ·))
    (hx : x.leaf = look (sideList false es)) (hy : y.leaf = look (sideList true es))
    (hxy : x.key < y.key) (h : readPair 0 (es.map out) = some 52) : Arc x y := by
  obtain ⟨n,hn⟩ := bounded es
  refine ⟨hxy,n,?_⟩
  intro m hm
  rw [pair_sample x y es m hs (fun e he => lt_of_lt_of_le (hn e he) hm) hx hy]
  exact h

end W19GraphSampling
