import ForcedEdges

namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire
open W402.LongestPath.Fixed.LocalCertificate.Capacity

inductive Command where
  | branch (u : Nat)
  | mark (u : Nat)
  | edge (u v : Nat)
  | short (u : Nat)
  | three
  | adjacent (u v : Nat)
  | high (u v : Nat)

structure Checked (n : Nat) (b : PackedBoard) where
  children : List PackedBoard
  close : AllExcluded n children → Excluded n b

private def finish {n : Nat} {b : PackedBoard} (closed : Excluded n b) : Checked n b :=
  ⟨[],fun _ => closed⟩

private def single {n : Nat} {b child : PackedBoard} (step : Excluded n child → Excluded n b) :
    Checked n b := ⟨[child],fun impossible => step impossible.1⟩

def certify (n : Nat) (b : PackedBoard) : Command → Option (Checked n b)
  | .branch u => if h : u < b.size then
      let v : Fin b.size := ⟨u,h⟩
      if ok : b.diagram.marked u = false ∧ (b.diagram.knownRow v).card < 3 then
        let children := b.fastChildren n v (fronts n u [])
        some ⟨children,fun all => split n b v [] ok children rfl all⟩
      else none
    else none
  | .mark u => if span : b.size = 21 then
      if h : u < b.size then
        let v : Fin b.size := ⟨u,h⟩
        if enough : (upperRow b.diagram b.diagram.markSet v).card ≤ 2 then
          some (single (mark_step n b span v enough))
        else none
      else none
    else none
  | .edge u v => if span : b.size = 21 then
      if uv : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,uv.1⟩
        let c : Fin b.size := ⟨v,uv.2⟩
        let available := upperRow b.diagram b.diagram.markSet a
        if ok : available.card ≤ minimum b.diagram a ∧ c ∈ available then
          some (single (edge_step n b span a c ok.1 ok.2))
        else none
      else none
    else none
  | .short u => if span : b.size = 21 then
      if h : u < b.size then
        let a : Fin b.size := ⟨u,h⟩
        if low : (upperRow b.diagram b.diagram.markSet a).card < minimum b.diagram a then
          some (finish (short_row n b span a low))
        else none
      else none
    else none
  | .three => if span : b.size = 21 then
      if many : 2 < b.diagram.markSet.card then
        some (finish (spanning_named_excluded n b span [] (Or.inr (Or.inl many))))
      else none
    else none
  | .adjacent u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,inside.1⟩
        let c : Fin b.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ c ∈ b.diagram.markSet ∧ b.diagram.edge u v = true then
          some (finish (spanning_named_excluded n b span []
            (Or.inr (Or.inr (Or.inl ⟨a,bad.1,c,bad.2.1,bad.2.2⟩)))))
        else none
      else none
    else none
  | .high u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.size := ⟨u,inside.1⟩
        let c : Fin b.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ b.diagram.edge u v = true ∧ 4 ≤ (b.diagram.knownRow c).card then
          some (finish (spanning_named_excluded n b span []
            (Or.inr (Or.inr (Or.inr ⟨a,bad.1,c,bad.2.1,bad.2.2⟩)))))
        else none
      else none
    else none

inductive Event where
  | step (cmd : Command)
  | reference (slot word : Nat)

def translate (n : Nat) (b : PackedBoard) (payload : Event × Nat) :
    Option (SlotMemo.Action PackedBoard Nat × Nat) :=
  match payload.1 with
  | .reference slot word => some (.reuse slot word,payload.2)
  | .step cmd => (certify n b cmd).map (fun c => (.split c.children,payload.2))

def machine (n depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Nat → Event × Nat) :
    SlotMemo.Program PackedBoard Nat where
  depth := depth
  destination := storeAt
  decode := fun b _ off => translate n b (read off)
  embeds := fun prior b word => prior.included b || prior.positiveEmbedding b (coordinate word)

private theorem all_of_members {n : Nat} (xs : List PackedBoard) (h : ∀ x ∈ xs, Excluded n x) :
    AllExcluded n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y mem => h y (List.mem_cons_of_mem _ mem))⟩

theorem completed (n depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Nat → Event × Nat)
    (fuel : Nat) (b : PackedBoard) (out : SlotMemo.State PackedBoard)
    (success : (machine n depth storeAt read).visit fuel b ⟨0,0,.empty⟩ = some out) : Excluded n b := by
  classical
  let p := machine n depth storeAt read
  let live := fun d : PackedBoard => ¬ Excluded n d
  have cover (d : PackedBoard) (pos off : Nat) (children : List PackedBoard) (next : Nat)
      (eq : p.decode d pos off = some (.split children,next)) (present : live d) :
      ∃ x ∈ children, live x := by
    change translate n d (read off) = some (.split children,next) at eq
    generalize data : read off = payload at eq
    obtain ⟨action,after⟩ := payload
    cases action with
    | reference slot word => simp [translate] at eq
    | step cmd =>
      cases h : certify n d cmd with
      | none => simp [translate,h] at eq
      | some checked =>
        have found : some ((SlotMemo.Action.split checked.children : SlotMemo.Action PackedBoard Nat),after) =
            some (.split children,next) := by simpa only [translate,h,Option.map_some] using eq
        have same : checked.children = children := by cases found; rfl
        by_contra impossible
        apply present
        apply checked.close
        apply all_of_members
        intro x hx
        exact Classical.byContradiction (fun notClosed => impossible ⟨x,same ▸ hx,notClosed⟩)
  have transport (prior current : PackedBoard) (word : Nat) (valid : p.embeds prior current word = true)
      (present : live current) : live prior :=
    fun impossible => present (copy n prior current word valid impossible)
  exact Classical.byContradiction ((p.visit_sound live cover transport fuel b ⟨0,0,.empty⟩ out (by trivial) success).2)

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire
