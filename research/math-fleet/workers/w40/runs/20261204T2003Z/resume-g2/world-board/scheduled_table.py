"""Generate a wave-scheduled single-file proof with each distinct geometric clause validated only once."""
from pathlib import Path
import argparse,hashlib,json,lzma,math
p=argparse.ArgumentParser(description=__doc__)
for n in ['base','cnf','schedule','out']:p.add_argument(n,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
s=a.base.read_text();s=s[:s.index('namespace W40Joint\nopen W40PackedBoard')]
base=a.base.read_text();start=base.index('namespace W40Joint\nopen W40PackedBoard');j=base[start:]
tapes=j[:j.index('def unionMask')]
parser=j[j.index('def parse : Nat'):j.index('def bits (offset')]
cover=base[base.index('namespace W40FullCover'):base.index('namespace W40Joint\nset_option',base.index('namespace W40FullCover'))]
s+=tapes+parser
schedule=json.loads(lzma.decompress(a.schedule.read_bytes()));assert len(schedule)==1;schedule=schedule[0]
rows=[list(map(int,l.split()[:-1])) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'cp']
indices=sorted(set().union(*map(set,schedule)));rank={r:i for i,r in enumerate(indices)}
def pack(ws,w):return sum(x<<(w*i) for i,x in enumerate(ws))
def array(ls):return '#['+','.join(hex(x) if x>16 else str(x) for x in ls)+']'
def entries(x,values,k):
    pages=[values[t:t+k] for t in range(0,len(values),k)]
    return ''.join(f'private def {x}{i} : Array Nat := {array(page)}\n' for i,page in enumerate(pages))+f'def {x}Data : Array (Array Nat) := #['+','.join(x+str(i) for i in range(len(pages)))+']\n'
records=[]
for idx in indices:
    cls=rows[idx];ls=[2*(abs(x)-1)+int(x>0) for x in cls];clause=pack(ls+[1],12);rec=idx+(clause<<16);assert rec.bit_length()<=68;records.append(rec)
s+=entries('rowPage',[pack(records[t:t+8],68) for t in range(0,len(records),8)],32)
s+='''
def reference (j : Nat) : Nat :=
  let w := (((rowPageData[j/256]?).getD #[])[j/8%32]?).getD 0
  (w >>> (68*(j%8))) % (2^68)
def projection : Nat → Nat → List W40PackedBoard.Lit
  | 0,_ => []
  | n+1,w => (((w>>>1)%2048,w.testBit 0))::projection n (w>>>12)
def payload (j : Nat) :=
  let r := reference j >>> 16
  projection (r.log2/12) r
'''
n=len(indices);bs=64;nb=(n+bs-1)//bs
s+=f'''def read (j : Nat) := if j<{n} then payload j else fallback
def agrees (j : Nat) := (rule ((reference j)%65536)).all fun l => (payload j).contains l
def inspectBlock (t : Nat) := (List.range {bs}).all fun k => if {bs}*t+k < {n} then agrees ({bs}*t+k) else true
def Audited : Prop := ∀ t, t < {nb} → inspectBlock t = true

theorem tableModels (audited : Audited) {{h : Coloring}} (pk : W40Rules.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h W40Rules.fixedUnits) (j : Nat) :
    modelsClause (fun n => W40Rules.atomValue h (W40GuardedRows.decode n)) (read j) := by
  by_cases hj : j < {n}
  · have ok := List.all_eq_true.mp (audited (j/{bs}) (by omega)) (j%{bs}) (List.mem_range.mpr (by omega))
    have eq : {bs}*(j/{bs})+j%{bs} = j := by omega
    simp only [eq,if_pos hj] at ok
    obtain ⟨l,hl,truth⟩ := rule_ok pk hn hu ((reference j)%65536)
    exact ⟨l,by simpa only [read,if_pos hj] using List.contains_iff_mem.mp (List.all_eq_true.mp ok l hl),truth⟩
  · simpa only [read,if_neg hj] using fallback_ok (fun n => W40Rules.atomValue h (W40GuardedRows.decode n))
'''
for i,wave in enumerate(schedule):
    mask=pack([0],1);words=[0]*((n+255)//256)
    for k in wave:idx=rank[k];words[idx//256]|=1<<(idx%256)
    s+=f'private def wave{i} : Array Nat := {array(words)}\n'
s+='def waveMasks : Array (Array Nat) := #['+','.join('wave'+str(i) for i in range(len(schedule)))+']\n'
s+=j[j.index('def bits (offset'):j.index('def globalIds')]
s+='''
def applyWaves (mask : Nat) (b : Board) : List Nat → Board
  | [] => b
  | w::ws =>
    let ids := numbers ((waveMasks[w]?).getD #[])
    applyWaves mask (sweep (ids.map read) mask b) ws

theorem waves_good {v : Nat → Bool} (rows : ∀ j, modelsClause v (read j)) (m : Nat)
    (ws : List Nat) (r : Nat) (b : Board) (hg : Good v r b) : Good v r (applyWaves m b ws) := by
  induction ws generalizing b with
  | nil => exact hg
  | cons w ws ih =>
    apply ih
    apply sweep_good _ _ hg
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact rows j

def checkRegions (rs : List Region) (ws : List Nat) :=
  let m := 2^(W40SharedWorlds.size rs)-1
  let b := W40SharedWorlds.populate rs 0 ⟨W40SharedWorlds.size rs,.empty⟩
  (conflicts (applyWaves m b ws) 1040 &&& m) == m

theorem refute {v : Nat → Bool} (modeled : ∀ j, modelsClause v (read j)) (rs : List Region) (ws : List Nat)
    (c : Region) (mem : c ∈ rs) (ok : holds v c) (pass : checkRegions rs ws = true) : False := by
  obtain ⟨r,_,hi,fit⟩ := select_world rs mem ok 0
  let m := 2^(W40SharedWorlds.size rs)-1
  let b := W40SharedWorlds.populate rs 0 ⟨W40SharedWorlds.size rs,.empty⟩
  have start : Good v r b := populate_good rs v r 0 ⟨W40SharedWorlds.size rs,.empty⟩ (W40MaskTrie.empty_good v r) fit
  have good : Good v r (applyWaves m b ws) := waves_good modeled m ws r b start
  have hit : m.testBit r = true := by simpa [m] using hi
  have eq : (conflicts (applyWaves m b ws) 1040 &&& m) = m := by simpa only [checkRegions,b,m,beq_iff_eq] using pass
  have bit := congrArg (fun x : Nat => x.testBit r) eq
  simp [Nat.testBit_and,conflicts_clear good _,hit] at bit

theorem bindRegion (rs : List Region) (ws : List Nat) (audited : Audited) (closed : checkRegions rs ws = true)
    {p q : Cube} (t : W40PackedBoard.Tree) (mem : region p q t ∈ rs)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  exact refute (tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)) rs ws _ mem (compatible t hp hq) closed

def members := (List.range 1899).map regionAt
def closed := checkRegions members (List.range waveMasks.size)
def Passed := Audited ∧ closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h := by
  have mem : regionAt i ∈ members := List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  exact bindRegion members _ verified.1 verified.2 (treeAt i) mem hp hq
end W40Joint
namespace W40FullPairs
abbrev Passed := W40Joint.Passed
abbrev pair_target := @W40Joint.geometric
end W40FullPairs
'''
# Packet and atomValue live in W40Coloring and W40Rules respectively in this proof.
s=s.replace('W40Rules.Packet','W40Coloring.Packet')
common=s
s+=cover+'namespace W40Joint\n'
for k in range(nb):
    s+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef cert{k} : PLift (inspectBlock {k} = true) := ⟨by decide +kernel⟩\n'
s+='''private theorem yesCons {p : Nat → Bool} {x : Nat} {xs : List Nat} (h : p x = true) (t : xs.all p = true) :
    (x::xs).all p = true := by simp only [List.all_cons,h,t,Bool.and_self]
set_option maxRecDepth 16384 in
theorem audited : Audited := by
  intro t lo
  have all : (List.range '''+str(nb)+''').all inspectBlock = true := '''+''.join(f'(yesCons cert{k}.down ' for k in range(nb))+'rfl'+')'*nb+'''
  exact List.all_eq_true.mp all t (List.mem_range.mpr lo)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def checked : PLift (closed = true) := ⟨by decide +kernel⟩
end W40Joint
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget ⟨W40Joint.audited,W40Joint.checked.down⟩
'''
(a.out/'Common.lean').write_text('import Init\n'+common.split('\n',1)[1])
(a.out/'Full.lean').write_text(s)
(a.out/'source.json').write_text(json.dumps({'source_bytes':len(s.encode()),'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'checked_rows':n,'audit_blocks':nb,'waves':len(schedule),'propagation_visits':sum(map(len,schedule))},indent=2)+'\n')
print((a.out/'source.json').read_text())
