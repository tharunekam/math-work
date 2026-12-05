"""Preserve local checker options and store geometric literals as short signed deltas within four-row pages."""
import re, sys
from pathlib import Path
from hashlib import sha256
from input_delta import code, zigzag
from assemble import numeral_table
from pack_seed19 import pack
from pools import info
from factor import compact
def generate(proof,lrat,out,g=4):
    b,rows,_=info(lrat);rows=rows[:len(b)];w=max(v for c in rows for v in c).bit_length()
    direct=[];diff=[]
    for i,r in enumerate(rows):
        if i%g==0:direct.append(pack(r,w));continue
        prev=rows[i-1];ds=[zigzag(x,prev[k] if k<len(prev) else 0) for k,x in enumerate(r)]
        diff.append(code(ds))
    t=compact(proof.read_text())
    t=t.replace('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n','')
    t=re.sub(r'(?m)^def (\w+) := (checkNums|checkRows) ',r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef \1 := \2 ',t)
    k1=t.index('def lit0');k2=t.index('def learn0',k1)
    t=t[:k1]+numeral_table('lA',direct,128)+numeral_table('lD',diff,128)+t[k2:]
    # Unlike the sorted learned and pool deltas, residuals preserve clause order exactly.
    decoder=f"""def residuals (w : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | n+1, x, prev =>
    if x <= 1 then [] else
    let z := ((x ^^^ (x-1))+1).log2-1
    let u := x >>> (z+1)
    let v := (z <<< w) + u % (2^w)
    let p := prev.headD 0
    let s := if v % 2 = 0 then p + v/2 else p-(v/2+1)
    s :: residuals w n (u >>> w) prev.tail
def inputPart (group : Nat) : Nat → List Nat
  | 0 => unroll {w} 4 (lARead group)
  | n+1 =>
    let x := lDRead (group*{g-1}+n)
    residuals (x%16) 4 (x/16) (inputPart group n)
"""
    idx=t.index('def db (i : Nat)');t=t[:idx]+decoder+t[idx:]
    t=t.replace(f'unroll {w} 4 (litRead i)',f'inputPart (i / {g}) (i % {g})')
    assert 'litRead i' not in t
    data=t.encode();out.write_bytes(data);print(len(data),sha256(data).hexdigest(),flush=True)
if __name__=='__main__':generate(*map(Path,sys.argv[1:4]),int(sys.argv[4]) if len(sys.argv)>4 else 4)
