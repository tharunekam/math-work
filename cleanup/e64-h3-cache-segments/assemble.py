"""Generate a segmented H3 Lean proof candidate. Unverified until pinned kernel replay.
All mathematical input and export claims are checked by the generated Lean checker;
Python is only a source generator, not a trusted proof oracle.
"""
from pathlib import Path
from hashlib import sha256
import json,sys
src=Path(sys.argv[1]); data=Path(sys.argv[2]); packed=Path(sys.argv[3]); output=Path(sys.argv[4]); raw=src.read_bytes(); assert sha256(raw).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8'
s=raw.decode(); plan=json.loads(data.read_text())['recommended_plan']; comp=json.loads(packed.read_text()); assert sha256(data.read_bytes()).hexdigest()==comp['summary']['source_sha256']; assert plan['budget']==2000
# Board equality is derived constructively on three Nat fields.
s=s.replace('structure PackedBoard where\n  size : Nat\n  edges : Nat\n  marks : Nat\n','structure PackedBoard where\n  size : Nat\n  edges : Nat\n  marks : Nat\n  deriving DecidableEq\n',1)
# Generalize the already accepted machine soundness proof to a certified input cache.
a=s.index('theorem completed (n depth : Nat)'); b=s.index('\nend W402.LongestPath.Fixed.LocalCertificate.ForcedWire',a); old=s[a:b]
head=old[:old.index('  classical')]; body=old[old.index('  classical'):old.index('  have safe : SlotMemo.Cache.Safe live')]
head=head.replace('theorem completed','theorem completedFrom',1).replace('(out : SlotMemo.State PackedBoard)','(initial out : SlotMemo.State PackedBoard)').replace('    (success :','    (safe : SlotMemo.Cache.Safe (fun d => ¬ Excluded n d) initial.cache)\n    (success :').replace('b ⟨0,0,.empty⟩ = some out) : Excluded n b := by','b initial = some out) :\n    SlotMemo.Cache.Safe (fun d => ¬ Excluded n d) out.cache ∧ Excluded n b := by')
assert 'initial = some out' in head
new=head+body+'''  have result := SlotMemo.Program.visit_sound p live cover transport fuel b initial out safe success
  refine ⟨result.1, ?_⟩
  have noLive : ¬ live b := result.2
  intro V _ G _ a b rules maximal realization
  apply noLive
  intro excluded
  exact excluded (V := V) G rules maximal realization
'''
s=s[:b]+'\n'+new+s[b:]
# Generic segment checker. Every input fact is a previous proof; every export
# is independently authenticated by the successful local visit and cache lookup.
helper='''
/-- All explicit cache entries have already been excluded. -/
def AllSlots (n : Nat) : List (Nat × PackedBoard) → Prop
  | [] => True
  | x :: xs => Excluded n x.2 ∧ AllSlots n xs

def slots (depth : Nat) : List (Nat × PackedBoard) → SlotMemo.Cache PackedBoard
  | [] => .empty
  | x :: xs => SlotMemo.Cache.put depth x.1 x.2 (slots depth xs)

private theorem slotsSafe (n depth : Nat) (xs : List (Nat × PackedBoard)) (ok : AllSlots n xs) :
    SlotMemo.Cache.Safe (fun d => ¬ Excluded n d) (slots depth xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact SlotMemo.Cache.put_safe _ depth x.1 x.2 _ (fun live => live ok.1) (ih ok.2)

def exportCheck (depth : Nat) (c : SlotMemo.Cache PackedBoard) : List (Nat × PackedBoard) → Bool
  | [] => true
  | x :: xs => decide (SlotMemo.Cache.get depth x.1 c = some x.2) && exportCheck depth c xs

private theorem exportsSafe (n depth : Nat) (c : SlotMemo.Cache PackedBoard)
    (safe : SlotMemo.Cache.Safe (fun d => ¬ Excluded n d) c)
    (xs : List (Nat × PackedBoard)) (ok : exportCheck depth c xs = true) : AllSlots n xs := by
  classical
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have found : SlotMemo.Cache.get depth x.1 c = some x.2 := of_decide_eq_true both.1
    refine ⟨?_, ih both.2⟩
    have noLive : ¬ (¬ Excluded n x.2) :=
      SlotMemo.Cache.get_safe (fun d => ¬ Excluded n d) depth x.1 c x.2 safe found
    intro V _ G _ a b rules maximal realization
    apply noLive
    intro excluded
    exact excluded (V := V) G rules maximal realization

def segmentCheck (p : Tape) (n fuel : Nat) (b : PackedBoard) (pos off : Nat)
    (ins outs : List (Nat × PackedBoard)) : Bool :=
  match (machine n p.slotWidth p.storeAt p.read).visit fuel b ⟨pos,off,slots p.slotWidth ins⟩ with
  | none => false
  | some out => exportCheck p.slotWidth out.cache outs

theorem segmentSound (p : Tape) (n fuel : Nat) (b : PackedBoard) (pos off : Nat)
    (ins outs : List (Nat × PackedBoard)) (prior : AllSlots n ins)
    (ok : segmentCheck p n fuel b pos off ins outs = true) : Excluded n b ∧ AllSlots n outs := by
  let start : SlotMemo.State PackedBoard := ⟨pos,off,slots p.slotWidth ins⟩
  change (match (machine n p.slotWidth p.storeAt p.read).visit fuel b start with
    | none => false
    | some out => exportCheck p.slotWidth out.cache outs) = true at ok
  cases h : (machine n p.slotWidth p.storeAt p.read).visit fuel b start with
  | none => rw [h] at ok; cases ok
  | some out =>
    rw [h] at ok
    have result := completedFrom n p.slotWidth p.storeAt p.read fuel b start out
      (slotsSafe n p.slotWidth ins prior) h
    exact ⟨result.2, exportsSafe n p.slotWidth out.cache result.1 outs ok⟩

def skeletonCheck (p : Tape) (n : Nat) (b : PackedBoard) (off : Nat) (children : List PackedBoard) : Bool :=
  match (p.read off).1 with
  | .reference _ _ => false
  | .step cmd => match certify n b cmd with
    | none => false
    | some c => decide (c.children = children)

theorem skeletonSound (p : Tape) (n : Nat) (b : PackedBoard) (off : Nat) (children : List PackedBoard)
    (all : AllExcluded n children) (ok : skeletonCheck p n b off children = true) : Excluded n b := by
  cases h : (p.read off).1 with
  | reference slot word => simp [skeletonCheck,h] at ok
  | step cmd =>
    cases c : certify n b cmd with
    | none => simp [skeletonCheck,h,c] at ok
    | some result =>
      have eq : result.children = children := by simpa only [skeletonCheck,h,c,decide_eq_true_eq] using ok
      apply result.close
      rw [eq]
      exact all
'''
idx=s.index('\nprivate def threeMarks'); s=s[:idx]+helper+s[idx:]
# Encode all checkpoint boards with exact 77-bit records (path plus at most seven chords).
indices={int(k):v for k,v in comp['node_to_board'].items()}; pages=comp['pages']; width=comp['summary']['record_bits']; root=sum((1<<(22*u+u+1))|(1<<(22*(u+1)+u)) for u in range(20)); chords=[(u,v) for u in range(21) for v in range(u+2,21)]; table=sum((u+32*v)<<(10*i) for i,(u,v) in enumerate(chords))
def tree(lo,hi):
    if hi-lo==1:return pages[lo]
    m=(lo+hi)//2;return f'(if i < {m} then {tree(lo,m)} else {tree(m,hi)})'
board=f'''
private def checkpointPage (i : Nat) : Nat := {tree(0,len(pages))}
private def chordTable : Nat := {hex(table)}
private def addCheckpointChords : Nat → Nat → PackedBoard → PackedBoard
  | 0, _, b => b
  | k+1, code, b =>
    if code = 0 then b else
      let pair := (chordTable >>> (10*((code % 256)-1))) % 1024
      addCheckpointChords k (code >>> 8) (b.addOld (pair % 32) (pair / 32))
private def board (i : Nat) : PackedBoard :=
  let code := (checkpointPage (i/16) >>> ({width}*(i%16))) % (2^{width})
  addCheckpointChords 7 (code >>> 21) ⟨21,{hex(root)},code % (2^21)⟩
'''
# Each chunk is an independent kernel reduction. Each skeleton node uses its
# own one-step checked children, in depth-first completion order.
chunks={c['root']:c for c in plan['chunk_descriptors']}; skel={c['i']:c for c in plan['skeleton_descriptors']}; statements=[]; proofs={}; excluded={}; uses={}
for c in chunks.values():
    for v in c['input'].values(): uses[v]=uses.get(v,0)+1

def listExpr(pairs):return '['+','.join(f'({slot},board {indices[v]})' for slot,v in pairs)+']'
def conj(terms):return '⟨'+','.join(terms+['True.intro'])+'⟩' if terms else 'True.intro'
# Right-associated pair constructors need explicit nesting, not an n-ary tuple in arbitrary structures.
def conj(terms):
    r='True.intro'
    for t in reversed(terms):r=f'⟨{t},{r}⟩'
    return r

def emit(i):
    if i in chunks:
        c=chunks[i]; ins=[(int(k),v) for k,v in c['input'].items()]; outs=sorted([(int(k),v) for k,v in c['output'].items()],key=lambda kv:-uses.get(kv[1],0)); name=f'c{i}'
        ps=[proofs[v] for _,v in ins]
        # bind input/output tables once and use the same concrete terms throughout.
        statements.append(f'private def in{i} : List (Nat × PackedBoard) := {listExpr(ins)}\nprivate def out{i} : List (Nat × PackedBoard) := {listExpr(outs)}\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem {name} : Excluded 21 (board {indices[i]}) ∧ AllSlots 21 out{i} :=\n  segmentSound packet 21 {c["fuel"]} (board {indices[i]}) {i} {c["offset"]} in{i} out{i}\n    {conj(ps)} (by decide +kernel)\n')
        excluded[i]=name+'.1'
        for j,(_,v) in enumerate(outs): proofs[v]=name+'.2'+'.2'*j+'.1'
    else:
        c=skel[i]
        for child in c['children']:emit(child)
        name=f's{i}'; kids='['+','.join(f'board {indices[v]}' for v in c['children'])+']'
        statements.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem {name} : Excluded 21 (board {indices[i]}) :=\n  skeletonSound packet 21 (board {indices[i]}) {c["offset"]} {kids}\n    {conj([excluded[v] for v in c["children"]])} (by decide +kernel)\n')
        excluded[i]=name;proofs[i]=name
emit(0)
newend=board+'\n'.join(statements)+f'''\nprivate theorem checkpointRoot : board {indices[0]} = PackedBoard.pack (pathDiagram 21) := by decide +kernel

theorem root_excluded : Excluded 21 (PackedBoard.pack (pathDiagram 21)) :=
  checkpointRoot ▸ {excluded[0]}
'''
a=s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem checked : (packet.run 21 128');b=s.index('\nend W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21',a);s=s[:a]+newend+s[b:]
# Correct existing extra docstring without suppressing a linter.
s=s.replace('/-! A four- or eight-cycle in graphs of order three through twelve with at most two marked vertices. -/','/-! A segmented spanning-path obstruction on 21 vertices with certified cache inputs and exports. -/',1)
assert s[s.index('theorem OMA.solution'):]==raw.decode()[raw.decode().index('theorem OMA.solution'):]
out=s.encode();output.write_bytes(out)
print(json.dumps({'source_bytes':len(out),'sha256':sha256(out).hexdigest(),'chunks':len(chunks),'skeleton':len(skel),'checkpoints':len(comp['node_to_board']),'generated_declarations_bytes':len(newend.encode()),'within_size_limit':len(out)<=524288,'exit_status':0,'scope':'candidate only, not Lean accepted'},indent=2))
