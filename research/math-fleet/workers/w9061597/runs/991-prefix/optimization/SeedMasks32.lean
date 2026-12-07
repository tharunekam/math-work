import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

-- Credit: @tharunekam. The registered Fermat evaluator is due to @astandrik.
namespace Prefix991.SeedMasks

open private FastSharp.keepLit FastSharp.runOf FastSharp.kOf FastSharp.leafF FastSharp.maxF FastSharp.cdivF FastSharp.sel FastSharp.jump FastSharp.K FastSharp.memState FastSharp.body FastSharp.sortCands FastSharp.minF FastSharp.findEnd FastSharp.lenL TernaryCheck.Cand from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

noncomputable section

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private abbrev sel {α : Sort u} (b : Bool) (yes no : α) : α :=
  Bool.rec (motive := fun _ => α) no yes b

private inductive Seeds where
  | empty
  | node (key value : Nat) (left right : Seeds)

private def Seeds.get (m : Nat) (t : Seeds) : Nat :=
  Seeds.rec (motive := fun _ => Nat) 0 (fun k v _ _ il ir =>
    sel (Nat.blt m k) il (sel (Nat.beq m k) v ir)) t

private def rowOK (m maskCode : Nat) : Bool :=
  (List.range 89).all (fun k => if 2^k*m ≤ 2^88+1 then
    Nat.testBit (maskCode-1) k == FastSharp.keepLit (2^k*m-1) else true)

private def Seeds.valid : Seeds → Bool
  | .empty => true
  | .node k v l r => rowOK k v && l.valid && r.valid

private theorem Seeds.get_valid (tree : Seeds) (m : Nat) (good : tree.valid = true)
    (found : Seeds.get m tree ≠ 0) : rowOK m (Seeds.get m tree) = true := by
  induction tree with
  | empty => exact False.elim (found rfl)
  | node k v l r il ir =>
    simp only [Seeds.valid, Bool.and_eq_true] at good
    obtain ⟨⟨hk, hl⟩, hr⟩ := good
    change (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) ≠ 0 at found
    change rowOK m (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) = true
    cases e : Nat.blt m k with
    | true =>
      rw [e] at found
      exact il hl found
    | false =>
      rw [e] at found
      cases f : Nat.beq m k with
      | true =>
        exact (Nat.eq_of_beq_eq_true f).symm ▸ hk
      | false =>
        rw [f] at found
        exact ir hr found

private def lookup (tree : Seeds) (m k r : Nat) : Bool :=
  let z := Seeds.get m tree
  if z ≠ 0 ∧ k < 89 ∧ r+1 ≤ 2^88+1 ∧ 2^k*m = r+1 then Nat.testBit (z-1) k
  else FastSharp.keepLit r

private theorem lookup_eq (tree : Seeds) (good : tree.valid = true) (m k r : Nat) :
    lookup tree m k r = FastSharp.keepLit r := by
  dsimp only [lookup]
  split
  · rename_i h
    obtain ⟨hz, hk, hr, hw⟩ := h
    have found := Seeds.get_valid tree m good hz
    have cert := List.all_eq_true.mp found k (List.mem_range.mpr hk)
    rw [if_pos (hw ▸ hr), hw, Nat.add_sub_cancel] at cert
    exact beq_iff_eq.mp cert
  · rfl

private def screen (tree : Seeds) (r : Nat) : Bool :=
  let w := Nat.add r 1
  let bit := Nat.land w (Nat.xor w r)
  lookup tree (Nat.div w bit) (Nat.log2 bit) r

private theorem screen_eq (tree : Seeds) (good : tree.valid = true) (r : Nat) :
    screen tree r = FastSharp.keepLit r := lookup_eq tree good _ _ r


private abbrev Certified := { t : Seeds // t.valid = true }

private def join (k v : Nat) (ok : rowOK k v = true) (l r : Certified) : Certified :=
  ⟨.node k v l.val r.val, by simp only [Seeds.valid, ok, l.property, r.property, Bool.and_self]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks0 : Certified := ⟨(.node 73 606824093048749410486401 (.node 23 4722366553238389395537 (.node 3 75576346507873202997471 (.node 1 2305843011361841313 .empty .empty) .empty) (.node 43 147573952591823896705 .empty .empty)) (.node 991 140737488357385 (.node 127 33554433 .empty .empty) (.node 5503 524289 .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks1 : Certified := ⟨(.node 16381 2361183390968403986433 (.node 8191 2305845345675903139 (.node 7927 35184407740417 .empty .empty) (.node 9343 32769 .empty .empty)) (.node 131071 598134334423585 (.node 94207 1 .empty .empty) (.node 149503 8388609 .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks2 : Certified := join 6121 180389152899 (by decide +kernel) masks0 masks1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks3 : Certified := ⟨(.node 1048447 139267 (.node 524287 536870947 (.node 524221 134742017 .empty .empty) (.node 786431 1 .empty .empty)) (.node 2029567 33 (.node 1048573 8390657 .empty .empty) (.node 2096893 1 .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks4 : Certified := ⟨(.node 64946143 8796093054977 (.node 33548287 563087392374785 (.node 16777183 1 .empty .empty) (.node 33554167 9007199254741025 .empty .empty)) (.node 2147477503 32769 (.node 67108351 144115188075888649 .empty .empty) (.node 2147483647 1 .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks5 : Certified := join 4194271 9223372036854808585 (by decide +kernel) masks3 masks4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks6 : Certified := join 262111 36902495348823425027 (by decide +kernel) masks2 masks5

private def keepSeed (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (screen masks6.val (Nat.succ n)) true false) r

private theorem keepSeed_eq (r : Nat) : keepSeed r = FastSharp.keepLit r := by
  cases r with
  | zero => rfl
  | succ n =>
    change sel (screen masks6.val (Nat.succ n)) true false = FastSharp.keepLit (Nat.succ n)
    rw [screen_eq _ masks6.property]
    cases FastSharp.keepLit (Nat.succ n) <;> rfl

private def scanF (accept : Nat → Bool) (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => FastSharp.maxF acc (FastSharp.cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      FastSharp.sel (Nat.ble (FastSharp.cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (FastSharp.sel (accept (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (FastSharp.maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

private def pathMassF (accept : Nat → Bool) (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => FastSharp.cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => FastSharp.cdivF (Nat.add P (Nat.mul r (scanF accept P L r ih L 0))) (Nat.add r 1))
    d

private def pmLit (accept : Nat → Bool) (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF accept P 4 3 0)
    (fun k _ => Nat.add (pathMassF accept P 4 3 (Nat.succ k)) 0) r

private def emitW (accept : Nat → Bool) (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) w) acc
        (FastSharp.sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (FastSharp.sel (accept (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

private def emitV (accept : Nat → Bool) (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW accept D N g e (Nat.add N 2) (FastSharp.jump D (Nat.mul 2 m)) acc)))
    f

private def subsets (accept : Nat → Bool) (D N b : Nat) (ts : List Nat) : Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV accept D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (accept : Nat → Bool) (ts : List Nat) (D N b : Nat) : List TernaryCheck.Cand :=
  subsets accept D N b ts 1 [] (emitV accept D N [] b 0 1 [])

private def node (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (FastSharp.sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (successors accept tops D (FastSharp.minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (FastSharp.lenL tops))))

private def run (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node accept k pm leaf fr ih) f

private def evaluate (accept : Nat → Bool) (s v bits : Nat)
    (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run accept (FastSharp.kOf s v bits) (pmLit accept (Nat.pow 2 (Nat.add bits 40)))
    (FastSharp.leafF tabs) fr 96 num den tops H sp

def runOf := evaluate keepSeed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem runOf_eq (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) :
    runOf s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  unfold runOf
  rw [show keepSeed = FastSharp.keepLit from funext keepSeed_eq]
  rfl

end
end Prefix991.SeedMasks

#print axioms Prefix991.SeedMasks.runOf_eq
