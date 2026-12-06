import W51WallBlockComposition

/-! Each inverse stage delays the influence of a new spatial input
on its emitted stream by one cell. A known leading stack can
therefore transmit a prescribed marker from a shorter input prefix,
while the remaining inputs stay completely free. -/
namespace W51.WallDelayedMarker

open W51.WallCascade W51.WallFiveReset W51.WallBlockComposition

private theorem emit_length (s : Pair) (xs : List Bool) : (emit xs s).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [emit,List.length_cons,ih]

theorem signal_length (s : List Pair) (xs : List Bool) : (signal s xs).length=xs.length := by
  induction s generalizing xs with
  | nil => rfl
  | cons a s ih => rw [signal,ih,emit_length]

private theorem emit_delay (s : Pair) (n : Nat) (x y : List Bool)
    (len : x.length=y.length) (same : x.take n=y.take n) :
    (emit x s).take (n+1)=(emit y s).take (n+1) := by
  induction n generalizing s x y with
  | zero => cases x <;> cases y <;> simp_all [emit]
  | succ n ih =>
    cases x with
    | nil => cases y <;> simp_all [emit]
    | cons a xs =>
      cases y with
      | nil => simp at len
      | cons b ys =>
        change a::xs.take n=b::ys.take n at same
        have head := (List.cons.inj same).1
        have tail := (List.cons.inj same).2
        subst b
        change s.2::(emit xs (advance s a)).take (n+1)=s.2::(emit ys (advance s a)).take (n+1)
        apply congrArg (List.cons _)
        exact ih (advance s a) xs ys (by change xs.length+1=ys.length+1 at len; omega) tail

theorem delay (known : List Pair) (n : Nat) (x y : List Bool)
    (len : x.length=y.length) (same : x.take n=y.take n) :
    (signal known x).take (n+known.length)=(signal known y).take (n+known.length) := by
  induction known generalizing n x y with
  | nil => exact same
  | cons a ss ih =>
    have eq := emit_delay a n x y len same
    have lens : (emit x a).length=(emit y a).length := by rw [emit_length,emit_length,len]
    simpa only [signal,List.length_cons,show n+(ss.length+1)=(n+1)+ss.length by omega] using
      ih (n+1) (emit x a) (emit y a) lens eq

structure Marker (k : Nat) where
  prefix : List Bool
  free : Nat
  resets : ∀ tail : List Bool, tail.length=free → ∀ a b : List Pair, a.length=k → b.length=k →
    run (prefix++tail) a=run (prefix++tail) b

private theorem finish (k : Nat) (m : Marker k) (ys : List Bool)
    (size : ys.length=m.prefix.length+m.free) (code : ys.take m.prefix.length=m.prefix)
    (a b : List Pair) (ha : a.length=k) (hb : b.length=k) : run ys a=run ys b := by
  let t := ys.drop m.prefix.length
  have ht : t.length=m.free := by
    change (ys.drop m.prefix.length).length=_
    rw [List.length_drop,size]; omega
  have eq := List.take_append_drop m.prefix.length ys
  rw [code] at eq
  rw [← eq]
  exact m.resets t ht a b ha hb

/-- Lift a marker through d already synchronized stages. Its free
suffix expands by d cells because none of the d newly unspecified
input bits reaches the next stack in time to alter its marker. -/
def extend {d k : Nat} (base : List Bool) (known : List Pair) (hknown : known.length=d)
    (ground : ∀ s : List Pair, s.length=d → run base s=known)
    (m : Marker k) (long : d≤m.prefix.length)
    (aligned : signal known (encode known (m.prefix++List.replicate m.free false))=
      m.prefix++List.replicate m.free false) : Marker (d+k) where
  prefix := base++(encode known (m.prefix++List.replicate m.free false)).take (m.prefix.length-d)
  free := m.free+d
  resets := by
    intro tail size a b ha hb
    let target := m.prefix++List.replicate m.free false
    let programmed := encode known target
    let n := m.prefix.length-d
    let fixed := programmed.take n
    let input := fixed++tail
    have lp : programmed.length=m.prefix.length+m.free := by
      change (encode known _).length=_
      rw [encoded_length,List.length_append,List.length_replicate]
    have lf : fixed.length=n := by
      change (programmed.take n).length=n
      rw [List.length_take,Nat.min_eq_left (by dsimp only [n]; omega)]
    have li : input.length=programmed.length := by
      change (fixed++tail).length=_
      rw [List.length_append,lf,size,lp]
      dsimp only [n]
      omega
    have pre : input.take n=programmed.take n := List.take_left' lf
    have synced := delay known n input programmed li pre
    have nm : n+known.length=m.prefix.length := by dsimp only [n]; omega
    rw [nm,aligned] at synced
    have prefix_hit : (signal known input).take m.prefix.length=m.prefix :=
      synced.trans List.take_left
    have sl : (signal known input).length=m.prefix.length+m.free := (signal_length _ _).trans (li.trans lp)
    have pieces (s : List Pair) (len : s.length=d+k) :
        (s.take d).length=d ∧ (s.drop d).length=k := by
      simp only [List.length_take,List.length_drop,len]
      omega
    have one (s : List Pair) (len : s.length=d+k) :
        run (base++input) s =
        run input known++run (signal known input) (run (signal (s.take d) base) (s.drop d)) := by
      calc
        _ = run (base++input) (s.take d++s.drop d) := congrArg _ (List.take_append_drop d s).symm
        _ = _ := by rw [append_run,split_layers,ground _ (pieces s len).1,split_layers]
    change run ((base++fixed)++tail) a=run ((base++fixed)++tail) b
    rw [List.append_assoc]
    change run (base++input) a=run (base++input) b
    rw [one a ha,one b hb]
    apply congrArg (List.append _)
    apply finish k m _ sl prefix_hit
    · rw [run_length]; exact (pieces a ha).2
    · rw [run_length]; exact (pieces b hb).2

#print axioms delay
#print axioms extend
end W51.WallDelayedMarker
