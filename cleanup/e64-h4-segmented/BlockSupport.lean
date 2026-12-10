namespace W402.LongestPath.Fixed.BlockPlanData
structure Data where
  boardCount : Nat
  recordCount : Nat
  idBits : Nat
  offsetBits : Nat
  boardPage : Nat → Nat
  recordPage : Nat → Nat
  boardIndexPage : Nat → Nat
  recordIndexPage : Nat → Nat
  boardOffsetBits : Nat
  recordOffsetBits : Nat
  rootId : Nat
private def boardPage13 (_i : Nat) : Nat :=
  0xd4211a6e234dcb4869688d2d2421a48234dc7086920e10d1c11a5a1e434dc3c869a920798d240f242d240f21a1e235182880b4c49428c0b5110c28c809a4814434702886968510d420a21a1e144342846a28310169d17031816850310d370621a3e2c0c605a480c435110c18c609a8a6e0c6349c7018c6a10310d1c0621a0c234900486a1878098d370121a1e02434b40486a1850098d6a1850098d18430a0141a1402435080486b50804868088d
private def recordPage13 (i : Nat) : Nat :=
  (if i < 1 then 0x6000403b38c2e2cc0a5412d045c0e703180a10102020be03dfb81c0328d4e3108bb028a09521a4865412602d80968184040000376cd76c04b40c0530dc22ec0a361e3855412602d60600002751366a09ac0c0520cce3108bb028e89a4205874616283980b402440600003732b56718a43680401c22eb0ab028e08941a804980a682000009c0e4f986e51a90661178c2e203033e38f0c3028405980ac81800007ae8c38075f1c7861814744dc116c3da08640c12a89a622887941a784180a181800008805315c59615544d4124c45210443d0093c20e063014d04060c10283880800001151c64b0e283490c202c70a1820507101030308081010000180000481 else 0x5f75954f0b0600900)
private def boardIndex13 (_i : Nat) : Nat :=
  0x56cab351a95d189fb3aa67cb494321a35c48851035fd3da764e15b534f668c657f2eb596a8d4426d48a8a8fe9da36e670c096e2a64c08a8fa1be2dc4a06909c0b809800
private def recordIndex13 (_i : Nat) : Nat :=
  0x7f473464a58a4923c42e81d40ce000
def p13 : Data := ⟨49, 10, 6, 13, boardPage13, recordPage13, boardIndex13, recordIndex13, 11, 12, 48⟩
end W402.LongestPath.Fixed.BlockPlanData

namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open W402.SlotMemo
open SimpleGraph

deriving instance DecidableEq for PackedBoard

/-- Every field has width at most 21, and at most two 2048-bit pages are needed. -/
private def field (page : Nat → Nat) (offset width : Nat) : Nat :=
  let i := offset / 2048
  let r := offset % 2048
  if r + width ≤ 2048 then (page i >>> r) % 2^width
  else ((page i >>> r) ||| (page (i+1) <<< (2048-r))) % 2^width

private def readMarks (page : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, off => 2^(field page off 5) ||| readMarks page k (off+5)

private def unpackEdge (e : Nat) : Nat × Nat :=
  let v := ((List.range 22).find? fun j => decide (e < (j+1)*j/2)).getD 0
  (e - v*(v-1)/2, v)

private def readEdges (page : Nat → Nat) : Nat → Nat → PackedBoard → PackedBoard
  | 0, _, b => b
  | k+1, off, b =>
    let edge := unpackEdge (field page off 8)
    readEdges page k (off+8) (b.addOld edge.1 edge.2)

private def Data.board (d : Data) (order i : Nat) : PackedBoard :=
  let off := field d.boardIndexPage (i*d.boardOffsetBits) d.boardOffsetBits
  let size := field d.boardPage off 5
  let marks := field d.boardPage (off+5) 2
  let endMarks := off+7+5*marks
  let base := PackedBoard.pack (pathDiagram order)
  let b : PackedBoard := ⟨size, base.edges, readMarks d.boardPage marks (off+7)⟩
  readEdges d.boardPage (field d.boardPage endMarks 4) (endMarks+4) b

inductive Task where
  | block (root offset : Nat) (inputs outputs : List (Nat × Nat))
  | combine (root offset : Nat) (children : List Nat)

private def readPairs (page : Nat → Nat) (width : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k+1, off => (field page off 8, field page (off+8) width) ::
      readPairs page width k (off+8+width)

private def Data.task (d : Data) (i : Nat) : Task :=
  let page := d.recordPage
  let off := field d.recordIndexPage (i*d.recordOffsetBits) d.recordOffsetBits
  let root := field page (off+1) d.idBits
  let pos := field page (off+1+d.idBits) d.offsetBits
  let rest := off+1+d.idBits+d.offsetBits
  if field page off 1 = 1 then
    let ni := field page rest 9
    let endInputs := rest+9+ni*(8+d.idBits)
    let no := field page endInputs 9
    .block root pos (readPairs page d.idBits ni (rest+9))
      (readPairs page d.idBits no (endInputs+9))
  else
    .combine root pos ((List.range (field page rest 5)).map fun j =>
      field page (rest+5+j*d.idBits) d.idBits)

private def Data.tasks (d : Data) : List Task := (List.range d.recordCount).map d.task

private def Task.requires : Task → List Nat
  | .block _ _ ins _ => ins.map Prod.snd
  | .combine _ _ children => children

private def Task.provides : Task → List Nat
  | .block root _ _ outs => root :: outs.map Prod.snd
  | .combine root _ _ => [root]

private def startCache (depth : Nat) (board : Nat → PackedBoard) (ins : List (Nat × Nat)) :
    Cache PackedBoard :=
  ins.foldl (fun c p => Cache.put depth p.1 (board p.2) c) .empty

private theorem startCache_safe (real : PackedBoard → Prop) (depth : Nat)
    (board : Nat → PackedBoard) (ins : List (Nat × Nat))
    (safe : ∀ i ∈ ins.map Prod.snd, ¬ real (board i)) :
    Cache.Safe real (startCache depth board ins) := by
  have go (xs : List (Nat × Nat)) (c : Cache PackedBoard) (hc : Cache.Safe real c)
      (h : ∀ p ∈ xs, ¬ real (board p.2)) :
      Cache.Safe real (xs.foldl (fun c p => Cache.put depth p.1 (board p.2) c) c) := by
    induction xs generalizing c with
    | nil => exact hc
    | cons p xs ih =>
      rw [List.foldl_cons]
      exact ih _ (Cache.put_safe real depth p.1 (board p.2) c (h p (by simp)) hc)
        (fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact go ins .empty trivial (fun p hp => safe p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))

private def localCheck (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (board : Nat → PackedBoard) : Task → Bool
  | .block root off ins outs =>
    match prog.visit 128 (board root) ⟨0,off,startCache prog.depth board ins⟩ with
    | none => false
    | some state => outs.all fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))
  | .combine root off children =>
    match prog.decode (board root) 0 off with
    | some (.split xs, _) => decide (xs = children.map board)
    | _ => false

private theorem local_sound
    (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (real : PackedBoard → Prop)
    (covers : ∀ x i b ys after, prog.decode x i b = some (.split ys,after) →
      real x → ∃ y ∈ ys, real y)
    (transports : ∀ old x image, prog.embeds old x image = true → real x → real old)
    (board : Nat → PackedBoard) (task : Task)
    (verified : localCheck prog board task = true)
    (safe : ∀ i ∈ task.requires, ¬ real (board i)) :
    ∀ i ∈ task.provides, ¬ real (board i) := by
  cases task with
  | block root off ins outs =>
    let initial : State PackedBoard := ⟨0,off,startCache prog.depth board ins⟩
    have checked : (match prog.visit 128 (board root) initial with
      | none => false
      | some state => outs.all fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))) = true :=
      verified
    have safeStart : Cache.Safe real initial.cache := startCache_safe real prog.depth board ins safe
    cases run : prog.visit 128 (board root) initial with
    | none => simp [run] at checked
    | some state =>
      have both := prog.visit_sound real covers transports 128 (board root) initial state safeStart run
      have all : outs.all (fun p => decide (Cache.get prog.depth p.1 state.cache = some (board p.2))) = true :=
        by simpa only [run] using checked
      intro i hi
      change i ∈ root :: outs.map Prod.snd at hi
      rcases List.mem_cons.mp hi with rfl | member
      · exact both.2
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
        exact Cache.get_safe real prog.depth p.1 state.cache (board p.2) both.1
          (of_decide_eq_true (List.all_eq_true.mp all p hp))
  | combine root off children =>
    cases found : prog.decode (board root) 0 off with
    | none => simp [localCheck,found] at verified
    | some pair =>
      obtain ⟨action,after⟩ := pair
      cases action with
      | reuse source image => simp [localCheck,found] at verified
      | split xs =>
        have equal : xs = children.map board := of_decide_eq_true
          (by simpa only [localCheck,found] using verified)
        intro i hi
        change i ∈ [root] at hi
        have same : i = root := by simpa using hi
        subst i
        intro live
        obtain ⟨y,hy,placed⟩ := covers (board root) 0 off xs after found live
        rw [equal] at hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact safe j hj placed

private def extendKnown (known : Nat) (ids : List Nat) : Nat :=
  ids.foldl (fun m i => m ||| 2^i) known

private def KnownSafe (real : PackedBoard → Prop) (board : Nat → PackedBoard) (known : Nat) : Prop :=
  ∀ i, known.testBit i = true → ¬ real (board i)

private theorem extendKnown_safe (real : PackedBoard → Prop) (board : Nat → PackedBoard)
    (known : Nat) (ids : List Nat) (safe : KnownSafe real board known)
    (closed : ∀ i ∈ ids, ¬ real (board i)) : KnownSafe real board (extendKnown known ids) := by
  induction ids generalizing known with
  | nil => exact safe
  | cons i ids ih =>
    change KnownSafe real board (extendKnown (known ||| 2^i) ids)
    apply ih
    · intro j hit
      rw [Nat.testBit_or] at hit
      rcases Bool.or_eq_true_iff.mp hit with old | new
      · exact safe j old
      · have eq : i = j := by
          by_contra neq
          simp [Nat.testBit_two_pow,neq,Ne.symm neq] at new
        subst j
        exact closed i (by simp)
    · exact fun j hj => closed j (List.mem_cons_of_mem _ hj)

private def runPlan : List Task → Nat → Option Nat
  | [], known => some known
  | task :: rest, known =>
    if task.requires.all (fun i => known.testBit i) then
      runPlan rest (extendKnown known task.provides)
    else none

private theorem runPlan_sound
    (prog : Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat))
    (real : PackedBoard → Prop)
    (covers : ∀ x i b ys after, prog.decode x i b = some (.split ys,after) →
      real x → ∃ y ∈ ys, real y)
    (transports : ∀ old x image, prog.embeds old x image = true → real x → real old)
    (board : Nat → PackedBoard) (tasks : List Task)
    (verified : ∀ t ∈ tasks, localCheck prog board t = true)
    (known out : Nat) (safe : KnownSafe real board known)
    (run : runPlan tasks known = some out) : KnownSafe real board out := by
  induction tasks generalizing known out with
  | nil =>
    have same : known = out := Option.some.inj run
    subst out
    exact safe
  | cons task rest ih =>
    by_cases yes : task.requires.all (fun i => known.testBit i) = true
    · have required : ∀ i ∈ task.requires, ¬ real (board i) :=
        fun i hi => safe i (List.all_eq_true.mp yes i hi)
      have closed := local_sound prog real covers transports board task
        (verified task (by simp)) required
      have safeNext := extendKnown_safe real board known task.provides safe closed
      exact ih (fun t ht => verified t (List.mem_cons_of_mem _ ht))
        _ out safeNext (by simpa only [runPlan,if_pos yes] using run)
    · simp [runPlan,yes] at run

private def Data.globalCheck (d : Data) : Bool :=
  match runPlan d.tasks 0 with
  | none => false
  | some known => known.testBit d.rootId

private theorem Data.excludes {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (order : Nat) (packet : Packet) (d : Data)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (locals : ∀ i : Fin d.recordCount,
      localCheck (program order 8 packet.destination (packet.read order)) (d.board order) (d.task i.val) = true)
    (global : d.globalCheck = true)
    (root : d.board order d.rootId = PackedBoard.pack (pathDiagram order)) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram order)).diagram).Real G.Adj (fun v => G.degree v)) := by
  let prog := program order 8 packet.destination (packet.read order)
  let real := fun d : PackedBoard => Nonempty (d.diagram.Real G.Adj (fun v => G.degree v))
  have covers (d : PackedBoard) (pos off : Nat) (xs : List PackedBoard) (next : Nat)
      (found : prog.decode d pos off = some (.split xs, next)) (live : real d) : ∃ x ∈ xs, real x := by
    obtain ⟨u, fronts, unmarked, short, rfl⟩ := split_shape order (packet.read order) d pos off next xs found
    obtain ⟨placed⟩ := live
    simpa only [PackedBoard.fastChildren_eq] using
      PackedBoard.covers G d placed order u fronts maximal (rules.floor _) short rules.cap
        unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free
  have transports (old current : PackedBoard) (image : PackedBoard → PackedBoard → Nat → Nat)
      (hit : prog.embeds old current image = true) (live : real current) : real old := by
    obtain ⟨placed⟩ := live
    rcases Bool.or_eq_true_iff.mp hit with included | mapped
    · exact PackedBoard.real_included old current included placed
    · exact Diagram.real_of_embedding (image old current)
        (PackedBoard.embedding_of_positive old current (image old current) mapped) placed
  have verified : ∀ t ∈ d.tasks, localCheck prog (d.board order) t = true := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact locals ⟨i,List.mem_range.mp hi⟩
  cases run : runPlan d.tasks 0 with
  | none => simp [Data.globalCheck,run] at global
  | some known =>
    have safe : KnownSafe real (d.board order) known :=
      runPlan_sound prog real covers transports (d.board order) d.tasks verified 0 known
        (by intro i hit; simp at hit) run
    have bit : known.testBit d.rootId = true := by simpa only [Data.globalCheck,run] using global
    have closed := safe d.rootId bit
    rw [root] at closed
    exact closed

end W402.LongestPath.Fixed.BlockPlanData
