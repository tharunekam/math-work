"""Package positive RUP into short, shared antecedent pools. Python reconstructs and replays each row."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import tempfile
import sys
from solve import TARGET, W93
from assemble import numeral_table
from pack_seed19 import pack
from pools import delta,info

def rice(values):
    if not values:return 16
    ds=delta(values)
    _,shift=min((sum(1+w+(d>>w) for d in ds),w) for w in range(0,14))
    x=1
    for d in reversed(ds):
        z=d>>shift;lo=d%(1<<shift)
        x=(((x<<shift)+lo)*2+1)<<z
    return x*16+shift

def compact(path,base_src,template,out,group,witness=True):
    ids,rs,refs=info(path)
    B=len(ids);L=len(refs);rs[B:]=[sorted(r) for r in rs[B:]]
    bm=[sum(1<<v for v in c) for c in rs]
    groups=[sorted(set().union(*(set(h) for h in refs[i:i+group]))) for i in range(0,L,group)]
    passes=0;largest=0;moves=0
    if witness:
        for i in range(B,len(rs)):
            pool=groups[(i-B)//group];m=bm[i];hh=[];steps=0
            while True:
                old=m;steps+=1;done=False
                for j in pool:
                    if j>=i:break
                    free=bm[j]&~m
                    if free==0:
                        hh.append(j);done=True;break
                    if free&(free-1)==0:
                        opposite=1<<((free.bit_length()-1)^1)
                        if opposite&m:continue
                        hh.append(j);m|=opposite
                if done:break
                if old==m:raise ValueError(f'dead propagation at row {i}')
            # Replay each produced hint against literal lists, independently of the bitset search.
            false=set(rs[i])
            for j in hh:
                live=[v for v in rs[j] if v not in false]
                if not live:break
                if len(live)!=1:raise ValueError(f'nonunit {i},{j}')
                false.add(live[0]^1)
            else:raise ValueError(f'no conflict at {i}')
            passes+=steps;largest=max(largest,steps);moves+=len(hh)
    lw=max(v for row in rs for v in row).bit_length()
    lit=numeral_table('lit',[pack(r,lw) for r in rs[:B]],128)
    learn=numeral_table('learn',[rice(r) for r in rs[B:]],128)
    # Keep big natural literals short enough for the parser, even on groups of hundreds of rows.
    # Group codes remain exact integer literals, with no external decoding dependence.
    pool=numeral_table('poolCode',[rice(p) for p in groups],16)
    tpl=template.read_text()
    for k,v in {'BOUND':B,'LW':lw,'LMAX':max(map(len,rs[B:])),'BASEMAX':max(map(len,rs[:B])),
                'GROUP':group,'PMAX':max(map(len,groups)),'NFUEL':max(32,largest)}.items():tpl=tpl.replace(k,str(v))
    source=base_src.read_text()
    start=source.index('def lit0');end=source.index('def rowOK ',start)
    source=source[:start]+lit+learn+pool+tpl+source[end:]
    start=source.index('set_option maxRecDepth 100000 in',start)
    end=source.index('theorem unsat ',start)
    block=64;nodes=[];numeric=''
    for a in range(B,B+L,block):
        b=min(B+L,a+block);numeric+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef sc{a} : PLift (Slice {a} {b}) := ⟨sliceOfCheck (n := {b-a}) (by decide +kernel)⟩\n'
        nodes.append((a,b,f'sc{a}.down'))
    oldroot=re.search(r'=> (span\d+to\d+) i lo',source[end:])[1]
    while len(nodes)>1:
        nxt=[]
        for j in range(0,len(nodes),2):
            if j+1==len(nodes):nxt.append(nodes[j]);continue
            a,m,n1=nodes[j];m2,b,n2=nodes[j+1];assert m==m2
            name=f'span{a}to{b}';numeric+=f'theorem {name} : Slice {a} {b} := joinSlices {n1} {n2}\n';nxt.append((a,b,name))
        nodes=nxt
    assert nodes[0][2]==oldroot
    source=source[:start]+numeric+source[end:]
    out.write_text(source)
    result={'target':TARGET,'group':group,'input_rows':B,'learned_rows':L,'total_reconstructed_hints':moves,
            'max_passes':largest,'sum_passes':passes,'bytes':out.stat().st_size,'cap':524288,
            'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'fully_replayed':witness,
            'section_bytes':{'input_lits':len(lit),'learned':len(learn),'pools':len(pool),'checks':len(numeric)}}
    print(json.dumps(result),flush=True)
    out.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('lrat',type=Path);a.add_argument('explicit',type=Path);a.add_argument('template',type=Path);a.add_argument('out',type=Path)
    a.add_argument('--group',type=int,default=128);a.add_argument('--quick',action='store_true')
    x=a.parse_args();compact(x.lrat,x.explicit,x.template,x.out,x.group,not x.quick)
