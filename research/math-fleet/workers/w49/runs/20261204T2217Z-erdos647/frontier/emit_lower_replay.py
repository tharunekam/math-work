"""Emit independently checked arithmetic mask goals for trimmed lower-wheel blocks."""
from pathlib import Path
import argparse
import json
from hashlib import sha256

HERE = Path(__file__).resolve().parent
OPTIONS = ['set_option maxHeartbeats 0 in', 'set_option maxRecDepth 100000 in']
BASE = '''module

public import SizeAwareWheelCover
public import Mathlib.Tactic.NormNum.Prime

/-! A proof-carrying prime rule keeps primality and coprimality outside the
    large numeral calculation. Every retained row still computes its inverse
    test, its size condition, and the complete periodic bit mask. -/

@[expose] public section
namespace W49.LowerWheelCover

structure Rule where
  p : ℕ
  inv : ℕ
  prime : p.Prime
  cop : Nat.Coprime 360360 p

def rawMask (start width : ℕ) (r : Rule) : ℕ :=
  W49.WheelCover.tile r.p
    (W49.WheelCover.rowBits r.p r.inv (W49.SizeAwareWheelCover.safeShifts start r.p))
    ((width / r.p + 3).log2 + 1) >>> (start % r.p)

def rawUnion (start width : ℕ) : List Rule → ℕ
  | [] => 0
  | r :: rs => rawMask start width r ||| rawUnion start width rs

private theorem mask_agrees (r : Rule) (start width : ℕ) :
    rawMask start width r = W49.SizeAwareWheelCover.primeMask start width (r.p, r.inv) := by
  have valid : r.p.Prime ∧ Nat.Coprime 360360 r.p := ⟨r.prime, r.cop⟩
  simp only [rawMask, W49.SizeAwareWheelCover.primeMask, if_pos valid]

private theorem union_agrees (start width : ℕ) (rs : List Rule) :
    rawUnion start width rs =
      W49.SizeAwareWheelCover.unionMask start width (rs.map fun r => (r.p, r.inv)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rawUnion, List.map_cons, W49.SizeAwareWheelCover.unionMask, mask_agrees, ih]

def Excludes (lo hi : ℕ) : Prop :=
  ∀ t : ℕ, lo ≤ t → t < hi → ¬ W49.FrontierWheelMath.Good (360360*t)

theorem excludes_block (start width : ℕ) (rs : List Rule)
    (mask : rawUnion start width rs % 2^width = 2^width-1) : Excludes start (start+width) := by
  intro t hlo hhi
  have agree := union_agrees start width rs
  rw [agree] at mask
  have h := W49.SizeAwareWheelCover.covered (rs.map fun r => (r.p, r.inv)) mask (t-start) (by omega)
  have eq : start + (t-start) = t := by omega
  rwa [eq] at h

theorem join {a b c : ℕ} (left : Excludes a b) (right : Excludes b c) : Excludes a c := by
  intro t hlo hhi
  by_cases cut : t < b
  · exact left t hlo cut
  · exact right t (by omega) hhi
'''

def choose_for_block(stage, start, width, ps):
    w=360360
    ks=(1,2,3,4,5,6,8,9,10,12,18,20,24)
    target=(1<<width)-1
    values=[]
    for p in ps:
        residues={k*pow(w,-1,p)%p for k in ks if (k*p)**2+k < w*stage['start_t']}
        mask=sum(1<<r for r in residues)
        span=p
        while span < p+width:
            mask |= mask << span
            span *= 2
        values.append((mask>>(start%p))&target)
    missing=target
    selection=[]
    for p,v in zip(ps,values):
        if v&missing:
            selection.append(p)
            missing &= ~v
    assert missing==0
    return selection


def prepare(stages, pruning):
    width=pruning['width']
    blocks=[]
    for s,maps in zip(stages,pruning['selection_bitmaps'],strict=True):
        for i,selected in enumerate(maps):
            start=s['start_t']+i*width
            size=min(width,s['end_t']+1-start)
            ps=[p for j,p in enumerate(s['rule_primes']) if (selected>>j)&1]
            blocks.append((s,start,size,ps))
    assert sum(b[2] for b in blocks)==27750027
    return blocks


def block_theorem(name,start,width,ps,priv=False):
    rows=', '.join('r'+str(p) for p in ps)
    scope='private ' if priv else ''
    return [*OPTIONS,f'{scope}theorem {name} : Excludes {start} {start+width} :=',
            f'  excludes_block {start} {width} [{rows}] (by decide +kernel)','']


def balanced(names):
    if len(names)==1:
        return names[0]
    m=len(names)//2
    return f'(join {balanced(names[:m])} {balanced(names[m:])})'


def emit(stages, pruning, output, full_width=65536, linear_full=False):
    blocks=prepare(stages,pruning)
    optimized=sorted({p for *_,ps in blocks for p in ps})
    base=[BASE,'']
    for p in optimized:
        base.append(f'def r{p} : Rule := ⟨{p}, {pow(360360,-1,p)}, by norm_num, by decide⟩')
    base+=['', '#print axioms excludes_block','end W49.LowerWheelCover','']
    (output/'LowerWheelRules.lean').write_text('\n'.join(base))
    begin=['module','','public import LowerWheelRules','','@[expose] public section','namespace W49.LowerWheelCover','']
    s,start,width,ps=max(blocks,key=lambda b:len(b[3]))
    tests=[]
    for test_width in (512,2048,8192):
        rows=choose_for_block(s,start,test_width,ps)
        tests += block_theorem('pilot_'+str(test_width),start,test_width,rows)
    tests+=['#print axioms pilot_512','#print axioms pilot_2048','#print axioms pilot_8192','end W49.LowerWheelCover','']
    (output/'LowerWheelPilot.lean').write_text('\n'.join(begin+tests))
    if full_width < pruning['width']:
        split=[]
        for s,first,size,rows in blocks:
            for start in range(first,first+size,full_width):
                width=min(full_width, first+size-start)
                split.append((s,start,width,choose_for_block(s,start,width,rows)))
        blocks=split
    full=begin[:]
    if linear_full:
        full[2]='public import LinearWheelTile'
    names=[]
    for idx,(_,first,size,rows) in enumerate(blocks):
        name='block_'+str(idx)
        obligation=block_theorem(name,first,size,rows,True)
        if linear_full:
            obligation=[s.replace('  excludes_block ', '  W49.LinearWheelTile.excludes_block ')
                        for s in obligation]
        full.extend(obligation)
        names.append(name)
    chunks=[]
    for i in range(0,len(names),32):
        batch=blocks[i:i+32]
        lo=batch[0][1]
        end=batch[-1][1]+batch[-1][2]
        name='joined_'+str(i//32)
        full+=['private theorem '+name+f' : Excludes {lo} {end} :=',
               '  '+balanced(names[i:i+32]),'']
        chunks.append(name)
    full += ['private theorem full_range : Excludes 1 27750028 :=', '  '+balanced(chunks),'',
             'theorem wheel_prefix_exclusion {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 27750027) :',
             '    ¬ W49.FrontierWheelMath.Good (360360*t) := full_range t lo (by omega)','',
             '#print axioms wheel_prefix_exclusion','end W49.LowerWheelCover','']
    (output/'LowerWheelCover.lean').write_text('\n'.join(full))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage_packet',type=Path)
    parser.add_argument('block_packet',type=Path)
    parser.add_argument('--output',type=Path,default=HERE/'lean')
    parser.add_argument('--full-width',type=int,choices=(2048,4096,8192,16384,32768,65536),default=65536)
    parser.add_argument('--linear-full',action='store_true',help='Use the single-reference tile recurrence.')

    args=parser.parse_args()
    raw=args.stage_packet.read_bytes()
    stage_packet=json.loads(raw); block_packet=json.loads(args.block_packet.read_bytes())
    assert sha256(raw).hexdigest()==block_packet['stages_sha256']
    args.output.mkdir(exist_ok=True,parents=True)
    emit(stage_packet['stages'],block_packet,args.output,args.full_width,args.linear_full)
