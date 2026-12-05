module
prelude
public import CrossingWindow

@[expose] public section
namespace Erdos41.SmoothStretchCrossing
open CrossingHorizon CrossingWindow

def segment (f : Nat → Nat) (b i : Nat) := f (b+i)-f b

theorem segment_increasing (f : Nat → Nat) (inc : Increasing f) (b : Nat) : Increasing (segment f b) := by
  intro i j lt
  have lo := mono inc (Nat.le_add_right b i)
  have order := inc (b+i) (b+j) (by omega)
  dsimp [segment]
  omega

private theorem lifted_sum (a : Nat) (xs : List Nat) :
    (xs.map (fun x => a+x)).sum=xs.sum+xs.length*a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]
    omega

theorem segment_unique (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (b : Nat) :
    ListTripleBridge.Unique (fun x => ∃i,segment f b i=x) := by
  intro u v hu hv lu lv eq
  let up := fun x => f b+x
  have supported (xs : List Nat) (hs : ∀x∈xs,∃i,segment f b i=x) :
      ∀y∈xs.map up,∃i,f i=y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,hi⟩ := hs x hx
    have ge := mono inc (Nat.le_add_right b i)
    refine ⟨b+i,?_⟩
    dsimp only [segment] at hi
    dsimp only [up]; omega
  have sums : (u.map up).sum=(v.map up).sum := by
    dsimp only [up]; rw [lifted_sum,lifted_sum,lu,lv,eq]
  have result := valid _ _ (supported u hu) (supported v hv) (by simpa using lu) (by simpa using lv) sums
  have decoded (xs : List Nat) : (xs.map up).map (fun a => a-f b)=xs := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,ih,up,Nat.add_sub_cancel_left]
  have out := result.map (fun x => x-f b)
  rwa [decoded,decoded] at out

/-- Triple uniqueness forces any local interval of nine times t ranks
to span at least nine times t cubed in value. -/
theorem spread (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (b t : Nat) :
    f (b+t)+9*t^3≤f (b+10*t) := by
  have value := lower (segment f (b+t)) (segment_increasing f inc _) (segment_unique f inc valid _) (3*t)
  have ord := mono inc (i:=b+t) (j:=b+10*t) (by omega)
  have cube : (3*t)*(3*t)*(3*t)=27*t^3 := by grind only
  have top : b+t+3*(3*t)=b+10*t := by omega
  dsimp only [segment] at value
  rw [cube,top] at value
  omega

private theorem walk (f : Nat → Nat) (b e W : Nat)
    (steps : ∀p,b≤p → p<e → f (p+1)≤f p+W) (p : Nat) (start : b≤p)
    (q : Nat) (stop : p+q≤e) : f (p+q)≤f p+q*W := by
  induction q with
  | zero => simp
  | succ q ih =>
    have prior := ih (by omega)
    have step := steps (p+q) (by omega) (by omega)
    rw [Nat.succ_mul]
    change f (p+q+1)≤_
    omega

/-- A small positive anchor added to an early middle term crosses
inside the same smooth stretch. All r offsets use its local gap bound. -/
theorem window (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t r W i j q : Nat) (steps : ∀p,b≤p → p<b+16*t → f (p+1)≤f p+W)
    (ipos : 0<i) (ij : i<j) (anchor : f i≤t^3) (low : b≤j) (early : j<b+t)
    (short : r≤t) (qr : q<r) :
    let S := f i+f j
    let c := crossing f S
    i<j ∧ j<c+q ∧ S≤f (c+q) ∧ f (c+q)≤S+r*W := by
  let S := f i+f j
  let c := crossing f S
  have fi : 0<f i := Nat.lt_of_le_of_lt (Nat.zero_le _) (inc _ _ ipos)
  have jval := mono inc (Nat.le_of_lt early)
  have room := spread f inc valid b t
  have high : S≤f (b+10*t) := by dsimp [S]; omega
  obtain ⟨hit,first⟩ := crossing_spec (f:=f) (t:=S) ⟨_,high⟩
  have top : c≤b+10*t := first _ high
  change S≤f c at hit
  have past : j<c := by
    by_cases le : c≤j
    · have cmp := mono inc le; dsimp only [S] at hit; omega
    · omega
  have pred : f (c-1)<S := by
    by_cases le : S≤f (c-1)
    · have wrong : c≤c-1 := first _ le
      omega
    · omega
  have chain := walk f b (b+16*t) W steps (c-1) (by omega) (q+1) (by omega)
  have endpoint : c-1+(q+1)=c+q := by omega
  rw [endpoint] at chain
  have budget := Nat.mul_le_mul_right W (show q+1≤r by omega)
  change i<j ∧ j<c+q ∧ S≤f (c+q) ∧ f (c+q)≤S+r*W
  exact ⟨ij,by omega,Nat.le_trans hit (mono inc (Nat.le_add_right c q)),by omega⟩

end Erdos41.SmoothStretchCrossing
#print axioms Erdos41.SmoothStretchCrossing.segment_unique
#print axioms Erdos41.SmoothStretchCrossing.spread
#print axioms Erdos41.SmoothStretchCrossing.window
