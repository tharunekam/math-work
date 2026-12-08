from pathlib import Path
import json
import sys
from gen_config import frac,ls
d=json.loads(Path(sys.argv[1]).read_text()); c=d['config']; w=c['w']; dest=Path(sys.argv[2]); e=d['e']
name=f'WitegRejectedConfig{w}';p=dest/(name+'.lean'); s=p.read_text()
ws=[w**i for i in range(1+max(5,(e+13)//(w.bit_length()-1)))]
catalog='''private theorem cfg_ext (a b : Config) (hw : a.w = b.w) (hz : a.Z = b.Z)
    (hr : a.residue = b.residue) (hb : a.base = b.base) (ht : a.terminals = b.terminals)
    (hc : a.tailCap = b.tailCap) (hv : a.valid = b.valid) : a = b := by
  cases a; cases b; congr <;> assumption

'''
catalog+=f'private def row (j : Nat) : List Nat := ({ls(ws)} : List Nat).filterMap fun wi =>\n  let p := 2^(j+1)*wi-1\n  if WitegDonorFilter.permitted {w} p then some p else none\n'
catalog+='''private theorem row_cons {j : Nat} {ks found rest : List Nat}
    (h : row j = found) (hs : ks.flatMap row = rest) :
    (j::ks).flatMap row = found ++ rest := by rw [List.flatMap_cons,h,hs]

'''
count=max(100,e+13);terms=set(c['terminals'])
for j in range(count):
    found=[n for a in ws if (n:=2**(j+1)*a-1) in terms]
    catalog+=f'private theorem row{j} : row {j} = {ls(found)} := by exact Eq.refl _\n'
catalog+=f'private theorem catalog_eq : (List.range {count}).flatMap row = {ls(c["terminals"])} := by\n  exact '
for j in range(count): catalog+=f'row_cons row{j} ('
catalog+='(rfl : ([] : List Nat).flatMap row = [])'+')'*count+'\n'
s=s.replace('theorem config_eq',catalog+'\ntheorem config_eq')
s=s.replace(' = cfg := by\n  rfl',' = cfg := by\n  exact cfg_ext _ _ rfl rfl rfl rfl catalog_eq rfl rfl')
p.write_text(s)
