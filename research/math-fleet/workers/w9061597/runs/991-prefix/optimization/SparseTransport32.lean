import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! A certified sparse supplier search agrees with the registered evaluator on all inputs. -/

-- Credit: @tharunekam. The reference supplier enumeration is due to @astandrik.
namespace Prefix991.SupplierRows

noncomputable section

open private FastSharp.K FastSharp.body FastSharp.emitV FastSharp.emitW FastSharp.findEnd FastSharp.jump FastSharp.kOf FastSharp.keepLit FastSharp.leafF FastSharp.lenL FastSharp.maxF FastSharp.memState FastSharp.minF FastSharp.node FastSharp.pmLit FastSharp.run FastSharp.runOf FastSharp.sel FastSharp.sortCands FastSharp.subsets FastSharp.successors TernaryCheck.Cand TernaryCheck.State from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev Cand := Nat × List Nat × Nat

private def powers : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w :: powers n (2*w)

private def put (D N : Nat) (g : List Nat) (e : Nat) (acc : List Cand) (w : Nat) : List Cand :=
  if D+1 < w ∧ w ≤ N+1 ∧ FastSharp.keepLit (w-1) = true then (w-1,g,e)::acc else acc

private def direct (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    if N+1 < w then acc else direct D N g e f (2*w) (put D N g e acc w)

private theorem fast_eq_direct (D N : Nat) (g : List Nat) (e : Nat) :
    ∀ f w acc, FastSharp.emitW D N g e f w acc = direct D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rfl
  | succ f ih =>
    intro w acc
    change (Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (FastSharp.emitW D N g e f (2*w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w-1,g,e)::acc) (FastSharp.keepLit (w-1))))
        (FastSharp.emitW D N g e f (2*w) acc) (Nat.ble w (D+1)))
      acc (Nat.blt (N+1) w)) = _
    simp only [ih, direct]
    by_cases hn : N+1 < w
    · have h : Nat.blt (N+1) w = true := by simpa using hn
      simp [h, hn]
    · have h : Nat.blt (N+1) w = false := by
        cases hb : Nat.blt (N+1) w with
        | false => rfl
        | true => exact False.elim (hn (Nat.blt_eq.mp hb))
      by_cases hd : w ≤ D+1
      · have d : Nat.ble w (D+1) = true := by simpa using hd
        simp [h, hn, d, put, Nat.not_lt.mpr hd]
      · have d : Nat.ble w (D+1) = false := by
          cases hb : Nat.ble w (D+1) with
          | false => rfl
          | true => exact False.elim (hd (Nat.le_of_ble_eq_true hb))
        have hp : D+1 < w := by omega
        cases keep : FastSharp.keepLit (w-1) <;> simp [h, hn, d, put, keep, hp, Nat.le_of_not_gt hn]

private theorem fold_above (D N : Nat) (g : List Nat) (e : Nat) (c w : Nat)
    (h : N+1 < w) (acc : List Cand) : (powers c w).foldl (put D N g e) acc = acc := by
  induction c generalizing w acc with
  | zero => rfl
  | succ c ih =>
    simp only [powers, List.foldl_cons]
    rw [ih (2*w) (by omega)]
    simp [put, Nat.not_le.mpr h]

private theorem direct_above (D N : Nat) (g : List Nat) (e f w : Nat) (h : N+1 < w)
    (acc : List Cand) : direct D N g e f w acc = acc := by
  cases f <;> simp [direct, h]

private theorem direct_eq_fold (D N : Nat) (g : List Nat) (e c : Nat) :
    ∀ f w acc, N+1 < 2^f*w → N+1 < 2^c*w →
      direct D N g e f w acc = (powers c w).foldl (put D N g e) acc := by
  induction c with
  | zero =>
    intro f w acc _ hc
    have h : N+1 < w := by simpa using hc
    exact direct_above D N g e f w h acc
  | succ c ih =>
    intro f w acc hf hc
    cases f with
    | zero =>
      have h : N+1 < w := by simpa using hf
      exact (fold_above D N g e (c+1) w h acc).symm
    | succ f =>
      by_cases h : N+1 < w
      · rw [direct_above D N g e (f+1) w h acc, fold_above D N g e _ w h acc]
      · simp only [direct, if_neg h, powers, List.foldl_cons]
        exact ih f (2*w) _ (by simpa only [Nat.pow_succ, Nat.mul_assoc] using hf)
          (by simpa only [Nat.pow_succ, Nat.mul_assoc] using hc)

private theorem powers_append (a b w : Nat) :
    powers (a+b) w = powers a w ++ powers b (2^a*w) := by
  induction a generalizing w with
  | zero => simp [powers]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [powers, List.cons_append]
    rw [ih]
    simp only [Nat.pow_succ, Nat.mul_assoc]

private def clippedPut (start D N : Nat) (g : List Nat) (e : Nat)
    (acc : List Cand) (w : Nat) : List Cand :=
  if start ≤ w then put D N g e acc w else acc

private theorem fold_before (start D N : Nat) (g : List Nat) (e a w : Nat)
    (hw : 0 < w) (h : 2^a*w ≤ start) (acc : List Cand) :
    (powers a w).foldl (clippedPut start D N g e) acc = acc := by
  induction a generalizing w acc with
  | zero => rfl
  | succ a ih =>
    have hp : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    have htwo : 2*w ≤ 2^a*(2*w) := Nat.le_mul_of_pos_left _ hp
    have hlast : 2^a*(2*w) ≤ start := by simpa only [Nat.pow_succ, Nat.mul_assoc] using h
    have hnot : ¬ start ≤ w := by omega
    simp only [powers, List.foldl_cons, clippedPut, if_neg hnot]
    exact ih (2*w) (by omega) hlast acc

private theorem fold_after (start D N : Nat) (g : List Nat) (e a w : Nat)
    (h : start ≤ w) (acc : List Cand) :
    (powers a w).foldl (clippedPut start D N g e) acc =
      (powers a w).foldl (put D N g e) acc := by
  induction a generalizing w acc with
  | zero => rfl
  | succ a ih =>
    simp only [powers, List.foldl_cons, clippedPut, if_pos h]
    exact ih (2*w) (by omega) _

private theorem clip_from_power (D N : Nat) (g : List Nat) (e a c w f : Nat)
    (hw : 0 < w) (ha : a ≤ c) (hf : N+1 < 2^f*(2^a*w)) (hc : N+1 < 2^c*w)
    (acc : List Cand) :
    FastSharp.emitW D N g e f (2^a*w) acc =
      (powers c w).foldl (clippedPut (2^a*w) D N g e) acc := by
  have ht : a+(c-a) = c := by omega
  have htail : N+1 < 2^(c-a)*(2^a*w) := by
    have eq : 2^(c-a)*(2^a*w) = 2^c*w := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel ha]
    simpa only [eq] using hc
  rw [fast_eq_direct, direct_eq_fold D N g e (c-a) f _ acc hf htail]
  have hsplit : powers c w = powers a w ++ powers (c-a) (2^a*w) := by rw [← powers_append, ht]
  rw [hsplit, List.foldl_append, fold_before _ _ _ _ _ _ w hw (Nat.le_refl _) acc]
  exact (fold_after (2^a*w) D N g e _ _ (Nat.le_refl _) acc).symm

private def supported (w : Nat) : Bool := decide (w ≤ 2^88+1) && FastSharp.keepLit (w-1)

private def listedPut (start D N : Nat) (g : List Nat) (e : Nat)
    (acc : List Cand) (w : Nat) : List Cand :=
  if start ≤ w ∧ D+1 < w ∧ w ≤ N+1 then (w-1,g,e)::acc else acc

private theorem sparse_fold (start D N : Nat) (g : List Nat) (e : Nat) (hN : N ≤ 2^88)
    (ws : List Nat) (acc : List Cand) :
    (ws.filter supported).foldl (listedPut start D N g e) acc =
      ws.foldl (clippedPut start D N g e) acc := by
  rw [List.foldl_filter]
  apply congrArg (fun f : List Cand → Nat → List Cand => ws.foldl f acc)
  funext a w
  by_cases hn : w ≤ N+1
  · have hb : w ≤ 2^88+1 := by omega
    by_cases hs : start ≤ w <;> by_cases hd : D+1 < w <;> cases hk : FastSharp.keepLit (w-1) <;>
      simp [supported, listedPut, clippedPut, put, hs, hd, hn, hb, hk]
  · by_cases hs : start ≤ w <;> by_cases hd : D+1 < w <;> by_cases hb : w ≤ 2^88+1 <;>
      cases hk : FastSharp.keepLit (w-1) <;> simp [supported, listedPut, clippedPut, put, hs, hd, hn, hb, hk]

private def answers (m : Nat) : List Nat := (powers 89 (2*m)).filter supported

/-- Fold only the retained increasing supplier shifts, preserving the original prepend order. -/
private def useAnswers (ws : List Nat) (D N : Nat) (g : List Nat) (e m : Nat)
    (acc : List Cand) : List Cand :=
  let base := 2*m
  let a := Nat.log2 ((D+1)/base)
  let start := FastSharp.jump D base
  if 0<m ∧ N ≤ 2^88 ∧ a ≤ 89 ∧ 2^a*base = start then
    ws.foldl (listedPut start D N g e) acc
  else FastSharp.emitW D N g e (N+2) start acc

private theorem grow (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem useAnswers_eq (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand)
    (ws : List Nat) (ok : answers m = ws) :
    useAnswers ws D N g e m acc = FastSharp.emitW D N g e (N+2) (FastSharp.jump D (2*m)) acc := by
  dsimp only [useAnswers]
  split
  · rename_i h
    obtain ⟨hm, hN, ha, hbase⟩ := h
    rw [← ok, answers, sparse_fold _ _ _ _ _ hN, ← hbase]
    apply Eq.symm
    apply clip_from_power
    · omega
    · exact ha
    · have hs : 0 < 2^(Nat.log2 ((D+1)/(2*m)))*(2*m) :=
        Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have hb : N+1 < 2^(N+2) := Nat.lt_trans (Nat.lt_succ_self (N+1)) (grow (N+2))
      exact Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ hs)
    · have hs := Nat.le_mul_of_pos_right (2^89) (show 0 < 2*m by omega)
      have hh : (2^88+1 : Nat) < 2^89 := by decide
      omega
  · rfl

private inductive Rows where
  | empty
  | node (key : Nat) (values : List Nat) (left right : Rows)

private def Rows.get (m : Nat) (t : Rows) : Option (List Nat) :=
  Rows.rec (motive := fun _ => Option (List Nat)) none (fun k v _ _ il ir =>
    Bool.rec (motive := fun _ => Option (List Nat))
      (Bool.rec (motive := fun _ => Option (List Nat)) ir (some v) (Nat.beq m k))
      il (Nat.blt m k)) t

private def Rows.valid : Rows → Bool
  | .empty => true
  | .node k v l r => (answers k == v) && l.valid && r.valid

private theorem Rows.get_valid (t : Rows) (m : Nat) (good : t.valid = true)
    (ws : List Nat) (mem : Rows.get m t = some ws) : answers m = ws := by
  induction t with
  | empty =>
    change none = some ws at mem
    cases mem
  | node k v l r il ir =>
    simp only [Rows.valid, Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨hk, hl⟩, hr⟩ := good
    change (Bool.rec (motive := fun _ => Option (List Nat))
      (Bool.rec (motive := fun _ => Option (List Nat)) (Rows.get m r) (some v) (Nat.beq m k))
      (Rows.get m l) (Nat.blt m k)) = some ws at mem
    cases eb : Nat.blt m k with
    | true => rw [eb] at mem; exact il hl mem
    | false =>
      rw [eb] at mem
      cases eq : Nat.beq m k with
      | false => rw [eq] at mem; exact ir hr mem
      | true =>
        rw [eq] at mem
        have e : m = k := Nat.eq_of_beq_eq_true eq
        exact (congrArg answers e).trans (hk.trans (Option.some.inj mem))

private abbrev Certified := { t : Rows // t.valid = true }
private abbrev Emitter := Nat → Nat → List Nat → Nat → Nat → List Cand → List Cand
private abbrev State := Nat × Nat × List Nat × Nat × Nat

private def reference (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand) : List Cand :=
  FastSharp.emitW D N g e (N+2) (FastSharp.jump D (2*m)) acc

private def emitFrom (t : Rows) (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand) : List Cand :=
  match Rows.get m t with
  | none => reference D N g e m acc
  | some ws => useAnswers ws D N g e m acc

private theorem emitFrom_eq (t : Certified) : emitFrom t.val = reference := by
  funext D N g e m acc
  unfold emitFrom
  cases h : Rows.get m t.val with
  | none => rfl
  | some ws => exact useAnswers_eq D N g e m acc ws (Rows.get_valid _ m t.property _ h)

private def join (key : Nat) (values : List Nat) (good : answers key = values) (l r : Certified) : Certified :=
  ⟨.node key values l.val r.val, by simp only [Rows.valid, good, beq_self_eq_true, l.property, r.property, Bool.and_self]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows0 : Certified := ⟨(.node 73 [9344,149504,38273024,172366376624742050299904,44125792415933964876775424] (.node 23 [368,1472,94208,1618481116086272,108614429106001839915008] (.node 3 [6,12,24,48,192,384,6144,786432,51539607552,824633720832,26388279066624,108086391056891904,55340232221128654848,226673591177742970257408] (.node 1 [32,128,8192,131072,524288,2147483648,2305843009213693952] .empty .empty) .empty) (.node 43 [5504,92341796864,6345679961356085755904] .empty .empty)) (.node 991 [7928,2029568,139470850960130048] (.node 127 [4261412864] .empty .empty) (.node 5503 [2885156864] .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1 : Certified := ⟨(.node 16381 [33548288,144088799796789248,2305420796748627968,38678542677943829122777088] (.node 8191 [16382,262112,1048448,1125762467889152,18012199486226432,18887160088469367160832] (.node 7927 [16624123904,265985982464,278906517548171264] .empty .empty) (.node 9343 [306151424] .empty .empty)) (.node 131071 [4194272,67108352,68718952448,1099503239168,4611650834055299072,73786413344884785152] (.node 94207 [] .empty .empty) (.node 149503 [1254122061824] .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows2 : Certified := join 6121 [12242,783488,12535808,3209166848,52578989637632,210315958550528,841263834202112] (by decide +kernel) rows0 rows1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows3 : Certified := ⟨(.node 1048447 [2096894,8588877824,137422045184] (.node 524287 [1048574,16777184,281474439839744] (.node 524221 [274842779648,70359751589888] .empty .empty) (.node 786431 [] .empty .empty)) (.node 2029567 [64946144] (.node 1048573 [2147477504,8796067856384] .empty .empty) (.node 2096893 [] .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows4 : Certified := ⟨(.node 64946143 [2128155213824,571272315261622943744] (.node 33548287 [4610841456058302464,18886006604014806892544] (.node 16777183 [] .empty .empty) (.node 33554167 [1073733344,302229067995854787313664] .empty .empty)) (.node 2147477503 [70368542818304] (.node 67108351 [536866808,2199006445568,9671332625825550483587072] .empty .empty) (.node 2147483647 [] .empty .empty))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows5 : Certified := join 4194271 [33554168,137437872128,38685321856390917382995968] (by decide +kernel) rows3 rows4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows6 : Certified := join 262111 [524222,549686607872,562879086460928,2360886003859416154112,9670189071808168567242752] (by decide +kernel) rows2 rows5

private def emitV (out : Emitter) (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (out D N g e m acc)))
    f

private def subsets (out : Emitter) (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV out D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (out : Emitter) (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets out D N b ts 1 [] (emitV out D N [] b 0 1 [])

private def node (out : Emitter) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (FastSharp.sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (successors out tops D (FastSharp.minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (FastSharp.lenL tops))))

private def run (out : Emitter) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node out k pm leaf fr ih) f

private theorem emitV_agrees : emitV reference = FastSharp.emitV := rfl

private theorem subsets_agrees : subsets reference = FastSharp.subsets := by
  unfold subsets FastSharp.subsets
  simp only [emitV_agrees]

private theorem successors_agrees : successors reference = FastSharp.successors := by
  unfold successors FastSharp.successors
  simp only [emitV_agrees, subsets_agrees]

private theorem node_agrees : node reference = FastSharp.node := by
  unfold node FastSharp.node
  simp only [successors_agrees]

private theorem run_agrees : run reference = FastSharp.run := by
  unfold run FastSharp.run
  simp only [node_agrees]

def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (emitFrom rows6.val) (FastSharp.kOf s v bits) (FastSharp.pmLit (Nat.pow 2 (Nat.add bits 40)))
    (FastSharp.leafF tabs) fr 96 num den tops H sp

theorem runOf_eq (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) :
    runOf s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  simp only [runOf, FastSharp.runOf, emitFrom_eq rows6, run_agrees]

end
end Prefix991.SupplierRows

#print axioms Prefix991.SupplierRows.runOf_eq
