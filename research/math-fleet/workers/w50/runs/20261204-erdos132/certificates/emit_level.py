"""Emit the shared catalogue or a bounded contiguous rooted-coverage kernel shard.

  python emit_level.py catalogue CoverageCatalogue.lean
  python emit_level.py shard CoverageFiveFirst.lean --sites 5 --parent 1 --start 0 --size 256

Parent is the global model ID from models.tsv. The proof only succeeds when every
row's model has eligible status and its decoded vertex and colour maps preserve
all edges of the ambient graph reconstructed by CoverageRooted.lean.
"""
import argparse
from pathlib import Path
import struct

p=Path(__file__).resolve().parent

def load():
    rows=[]
    for line in (p/'models.tsv').read_text().splitlines():
        ident,tag,n,pattern=line.split();assert int(ident)==len(rows)
        code=sum(int(c)*4**i for i,c in enumerate(pattern));rows.append((int(n),tag=='K',code))
    return rows

def array(name,typ,values):
    lines=[f'@[expose] def {name} : Array {typ} := #[']
    groups=[', '.join(map(str,values[i:i+30])) for i in range(0,len(values),30)]
    return lines+[',\n'.join(groups)+']']

def catalogue(models):
    lines=['module','public import Init','public section','set_option maxRecDepth 4096','namespace Erdos132.Coverage.Catalogue',
           f'abbrev Id := Fin {len(models)}']
    for name,typ,values,default in [('sites','Nat',[s for s,k,c in models],'0'),('codes','Nat',[c for s,k,c in models],'0'),('kept','Bool',['true' if k else 'false' for s,k,c in models],'false')]:
        pages=[]
        for first in range(0,len(values),64):
            page=f'{name}Page{first//64}';pages.append(page);lines+=array(page,typ,values[first:first+64])
        lines+=array(name+'Array',f'(Array {typ})',pages)
        lines += [f'@[expose] def {name} (id : Id) : {typ} :=', f'  ((({name}Array[id.val/64]?).getD #[])[id.val%64]?).getD {default}','']
    nine=[i for i,(n,kept,_) in enumerate(models) if n==9 and kept]
    if len(nine)!=4:raise ValueError('unexpected number of retained nine-site models')
    identifiers=', '.join(map(str,nine))
    triples=', '.join(f'(9, {models[i][2]}, true)' for i in nine)
    lines+=['@[expose] def eligible (n : Nat) (id : Id) : Bool := !(kept id) || (sites id == n)',
            '',
            'theorem eligible_iff (n : Nat) (id : Id) :',
            '    eligible n id = true ↔ kept id = false ∨ sites id = n := by',
            '  cases h : kept id <;> simp [eligible, h]',
            '',
            'theorem retained_nine_entries :',
            f'    ([{identifiers}] : List Id).map (fun id => (sites id, codes id, kept id)) =',
            f'      [{triples}] := by decide',
            '',
            'end Erdos132.Coverage.Catalogue','',
            '#print axioms Erdos132.Coverage.Catalogue.eligible_iff',
            '#print axioms Erdos132.Coverage.Catalogue.retained_nine_entries']
    return '\n'.join(lines)+'\n'

def shard(models,n,parent,start,size,block):
    assert 5<=n<=10 and 0<=parent<len(models) and models[parent][:2]==(n-1,True)
    assert size>0 and block>0 and size%block==0 and size//block & (size//block-1)==0
    per=4**(n-1);assert 0<=start and start+size<=per
    parents=[i for i,r in enumerate(models) if r[0:2]==(n-1,True)]; first=parents.index(parent)*per+start
    with (p/f'witnesses-{n}.bin').open('rb') as f:f.seek(first*8); words=struct.unpack('<'+'Q'*size,f.read(8*size))
    pre=f'namespace Erdos132.Coverage.ShardN{n}P{parent}R{start}S{size}'
    lines=['module','public import CoverageCatalogue','public import CoverageRooted','public section',pre,
           'open Erdos132.Coverage Erdos132.Coverage.Catalogue',f'abbrev P := {models[parent][2]}','']
    for offset in range(0,size,block):
        r=start+offset;ws=', '.join(map(str,words[offset:offset+block]));lines += [
           f'theorem block_{block}_{r} : Batch.Range sites codes (eligible {n}) {n-1} P {r} {block} :=',
           f'  Batch.sound (by decide) sites codes (eligible {n}) {n-1} P [{ws}] {r} (by decide)']
    b=block*2
    while b<=size:
        for offset in range(0,size,b):
            r=start+offset;lines += [f'theorem block_{b}_{r} : Batch.Range sites codes (eligible {n}) {n-1} P {r} {b} :=',f'  Batch.join block_{b//2}_{r} block_{b//2}_{r+b//2}']
        b*=2
    lines+=[f'#print axioms block_{size}_{start}','',pre.replace('namespace ','end ')];return '\n'.join(lines)+'\n'

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('mode',choices=['catalogue','shard']);cli.add_argument('output',type=Path)
    cli.add_argument('--sites',type=int,default=5);cli.add_argument('--parent',type=int,default=1);cli.add_argument('--start',type=int,default=0);cli.add_argument('--size',type=int,default=16);cli.add_argument('--block',type=int,default=4)
    a=cli.parse_args();mods=load();text=catalogue(mods) if a.mode=='catalogue' else shard(mods,a.sites,a.parent,a.start,a.size,a.block);a.output.write_text(text)
