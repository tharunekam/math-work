"""Encode per-row scan directions while removing satisfied parents from subsequent passes."""
from collections import Counter
import argparse,json,re
from pathlib import Path
from render import data,digest
from compact import decode_pools

def runpool(entries,m,even,mode):
    todo=entries if mode%2==0 else list(reversed(entries))
    truth=((m&even)<<1)|((m^(m&even))>>1)
    chain=[];visits=0
    for step in range(80):
        later=[];before=m
        for j,c in todo:
            visits+=1
            if c&truth:continue
            left=c&~m
            if not left:return chain+[j],visits
            if left&(left-1):later.append((j,c));continue
            m|=(left<<1) if left&even else (left>>1);truth|=left;chain.append(j)
        if before==m:raise ValueError('Propagation stalled')
        todo=list(reversed(later)) if mode//2 else later
    raise ValueError('Depth exceeded')

def transform(src,d):
    even=sum(1<<(2*i) for i in range(len(d['codes'])));b=len(d['ids'])
    masks=[sum(1<<j for j in set(c)) for c in d['literals']]
    pools=decode_pools(src,len(d['hints']))
    g=int(re.search(r'poolValues \(off / (\d+)\)',src)[1])
    plans=[];visits=0;hints=0
    for k in range(len(d['hints'])):
        idx=b+k;entries=[(j,masks[j]) for j in pools[k//g] if j<idx]
        opts=[]
        for mode in range(4):
            hs,checks=runpool(entries,masks[idx],even,mode);opts.append((checks,len(hs),mode))
        checks,length,mode=min(opts);plans.append(mode);visits+=checks;hints+=length
    st=src.index('/-- Try available antecedents.');en=src.index('def rowOK (',st)
    packed=','.join(hex(sum(v<<(2*j) for j,v in enumerate(plans[i:i+64]))) for i in range(0,len(plans),64))
    prog=f'''def scanPlan : Array Nat := #[{packed}]
def evenBits : Nat := {hex(even)}

/-- The sound RUP checker replays every hint returned by this search. -/
def sweep (m t : Nat) (hs : List Nat) (later : List (Nat × Nat)) :
    List (Nat × Nat) → Nat × Nat × List Nat × List (Nat × Nat) × Bool
  | [] => (m,t,hs,later,false)
  | (j,c) :: rows =>
    if c &&& t ≠ 0 then sweep m t hs later rows else
    let left := c - (c &&& m)
    if left = 0 then (m,t,j :: hs,later,true)
    else if left &&& (left-1) = 0 then
      let other := if left &&& evenBits = 0 then left >>> 1 else left <<< 1
      sweep (m ||| other) (t ||| left) (j :: hs) later rows
    else sweep m t hs ((j,c) :: later) rows

def close (turn : Bool) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → List Nat
  | 0, _, _, _, _ => []
  | count+1, m, t, hs, rows =>
    let (next, truth, acc, later, done) := sweep m t hs [] rows
    if done then acc.reverse else if next = m then []
    else close turn count next truth acc (if turn then later else later.reverse)

def hints (i : Nat) : List Nat :=
  let off := i - {b}
  let mode := ((scanPlan.getD (off / 64) 0) >>> (2*(off % 64))) % 4
  let rows := prep i (poolValues (off / {g}))
  let m := clauseBits (db i)
  let e := m &&& evenBits
  let t := (e <<< 1) ||| ((m-e) >>> 1)
  close (decide (2 ≤ mode)) 80 m t [] (if mode % 2 = 0 then rows else rows.reverse)
'''
    return src[:st]+prog+src[en:],dict(selectors=Counter(plans),source_derived_RUP_hints=hints,total_scan_visits=visits)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('source','trace','output'):p.add_argument(k,type=Path)
    a=p.parse_args();s,r=transform(a.source.read_text(),data(a.trace))
    a.output.write_text(s)
    print(json.dumps(dict(source_bytes=len(s.encode()),source_sha256=digest(s.encode()),**r),indent=2))
