"""Check four real geometric cells through the selected directions of the full 8,779-row table."""
import argparse,json,lzma
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for arg in ['cnf','seeds','trees','directions','out']:p.add_argument(arg,type=Path)
a=p.parse_args();cases=[0,141,142,191]
addr=lambda v:2*(abs(v)-1)+int(v>0)
rows=[list(map(addr,map(int,l.split()[:-1]))) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'cp']
directions=json.loads(lzma.decompress(a.directions.read_bytes()))
ranks={j:i for i,j in enumerate(sorted({j for d in directions for j,_ in d}))}
def tree(it):
    x=next(it)
    if not x:return [[]]
    ys=tree(it);ns=tree(it)
    return [[addr(x)]+z for z in ys]+[[addr(-x)]+z for z in ns]
worlds=[]
for i,(s,t) in enumerate(zip(a.seeds.read_text().splitlines(),a.trees.read_text().splitlines(),strict=True)):
    if i in cases:
        s,t=s.split(),t.split();assert s[:2]==t[:2]
        it=iter(map(int,t[4:]))
        for extra in tree(it):worlds.append(set(list(map(addr,map(int,s[2:])))+extra))
        assert next(it,None) is None
assert len(worlds)==7
keep=set()
for seed in worlds:
    facts=set(seed);deps={};dead=None
    for wi,w in enumerate(directions):
        for j,heads in w:
            row=rows[j];pre=facts.copy()
            for i,x in enumerate(row):
                conditions=tuple(y^1 for k,y in enumerate(row) if k!=i)
                if heads>>i & 1 and x not in facts and all(y in pre for y in conditions):
                    facts.add(x);deps[x]=(wi,j,conditions)
                    if x^1 in facts:dead=(x,x^1);break
            if dead is not None:break
        if dead is not None:break
    assert dead is not None
    refs=list(dead);seen=set()
    while refs:
        x=refs.pop()
        if x in seed or x in seen:continue
        seen.add(x);w,j,ls=deps[x];keep.add((w,j));refs.extend(ls)
groups={}
for wi,j in sorted(keep):
    rank=ranks[j];groups.setdefault((wi,rank//256),[]).append(rank)
def lst(x):return '['+','.join(map(str,x))+']'
s='''import DirectedBlocks
namespace W40DirectedPilot
open W40PackedBoard W40SharedWorlds W40DirectedWorlds W40Coloring W40Reflection W40PairData W40FullPairs W40Joint
def selectPage (wave page : Nat) (selected : List Nat) :=
  (directedBlock wave page).filter fun row => selected.contains row.1
'''
program=[(ranks[j],m) for wi,w in enumerate(directions) for j,m in w if (wi,j) in keep]
s+='def program : List (Nat×Nat) := ['+','.join(f'({j},{m})' for j,m in program)+']\n'
s+='def regions := '+lst(cases)+'.map W40Joint.regionAt\n'
s+='''def start := populate regions 0 ⟨size regions,W40MaskTrie.Trie.empty⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def initial : {b : Board // start = b} := by
  refine ⟨?value,?eq⟩
  case eq => conv => lhs; reduce
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def calculated : {b : Board // applyRows W40Joint.read 127 program initial.val = b} := by
  refine ⟨?value,?eq⟩
  case eq => conv => lhs; reduce
def finalBoard := calculated.val
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def checked : PLift (((conflicts finalBoard 1040) &&& 127) = 127) := ⟨by decide +kernel⟩
theorem impossible {v : Nat → Bool} (modeled : ∀ i,modelsClause v (W40Joint.read i))
    (c : Region) (hc : c ∈ regions) (fit : holds v c) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world regions hc fit 0
  have clean : Good v r start := populate_good regions v r 0 _ (W40MaskTrie.empty_good v r) legal
  have initialGood : Good v r initial.val := initial.property ▸ clean
  have good : Good v r finalBoard := by
    unfold finalBoard
    rw [←calculated.property]
    exact apply_good W40Joint.read modeled 127 program initial.val initialGood
  have within : (127:Nat).testBit r = true := by
    have n : size regions = 7 := by decide +kernel
    have inside : r < 7 := n ▸ hi
    change ((2^7-1 : Nat)).testBit r = true
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside
  have atBit := congrArg (fun bits : Nat => bits.testBit r) checked.down
  simp [Nat.testBit_and,conflicts_clear good _,within] at atBit
theorem geometric {i : Nat} (member : i ∈ '''+lst(cases)+''') (audited : W40Joint.Audited)
    {h : Coloring} (a : Holds h (cube (left (record i)))) (b : Holds (mirror h) (cube (right (record i)))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply impossible (tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)) (W40Joint.regionAt i)
  · exact List.mem_map.mpr ⟨i,member,rfl⟩
  · exact W40SharedGeometry.compatible _ a b
end W40DirectedPilot
#print axioms W40DirectedPilot.geometric
'''
(a.out/'DirectedPilot.lean').write_text(s)
(a.out/'directed-pilot-summary.json').write_text(json.dumps({'regions':cases,'worlds':len(worlds),'retained_steps':len(keep),'visited_pages':len(groups)},indent=2)+'\n')
