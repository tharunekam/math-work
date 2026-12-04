#!/usr/bin/env python3
"""Replay both rank pilot fixtures with the Strong guard and frozen source algorithms."""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
r=Path(__file__).resolve().parent;g=r.parents[1]/'generator'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();mf=json.loads((r/'fixtures.json').read_text())
for path,digest in (mf['python_generator_sources']|mf['upstream_fixtures']).items():
    if sha(g/path)!=digest:raise ValueError('Frozen input changed: '+path)
sys.path.insert(0,str(g))
from durable_sharp_v9_residue import Model
from quantized_cutoff_exact import round_cutoff
from rank_cutoff_experiment import Bits,decode_codes
rows=[]
for fixture in mf['fixtures']:
    strong=Model('high',(g/'SevenArith.snapshot.lean').read_text(),2**21,7,fixture['window'],8,True,True,mersenne_odd_tail=True,reserved_none=True)
    if fixture['label']=='Legacy15':
        original=json.loads((g/'sharp-packing-pilot-2097152.json').read_text());tree=original['certificate']
    else:
        original=json.loads((g/'rank-packing-pilot-v9-strong.json').read_text());source={v['id']:v for v in original['records']}
        def unpack(i):
            node=source[i];return [node['old_U'],node['old_V'],[[p,unpack(child)] for p,child in node['children']]]
        tree=unpack(original['top']['id'])
    bits=Bits();trace=[];ranks=[];old_exact_varint_bits=[0];old_grid_bits=[0]
    def walk(node,X,N):
        U,V,children=node;params=strong.params(X);S,Z,O,_=params;k=len(children);known={p for p in X if N<=p};expected=[p for p,_ in children]
        candidates=lambda h:[p for p in strong.range_candidates(X,O,S,N,h) if not strong.skip(p,known,S,Z)]
        if not strong.sharp(X,params,U,V) or candidates(U)!=expected:raise ValueError('Archived Strong guard/children disagree')
        old_exact_varint_bits[0]+=1 if U==N and not children else 2+8*max(1,((U-N).bit_length()+6)//7)
        old_grid_bits[0]+=1 if U==N else 15
        if k==0 and N>=5 and strong.sharp(X,params,N,fixture['window']*N):new=N
        else:
            h=max(5,N);fuel=512
            while not strong.rough(params,h):
                if fuel==0:raise ValueError('Lean ceiling fuel would be exhausted')
                h*=2;fuel-=1
            H=round_cutoff(N,h,8);broad=candidates(H)
            if broad[:k]!=expected:raise ValueError('Rank prefix differs from explicit children')
            new=broad[k] if k<len(broad) else H
        if not strong.sharp(X,params,new,fixture['window']*new) or candidates(new)!=expected:raise ValueError('Decoded Strong guard/children disagree')
        bits.emit(k,None);ranks.append(k);trace.append([new,fixture['window']*new,expected])
        for p,child in children:walk(child,[p]+X,p+1)
    walk(tree,fixture['X'],fixture['N'])
    decoded=list(decode_codes(bytes(bits.data),len(trace)))
    assert [k for k,e,_ in decoded]==ranks and all(e is None for _,e,_ in decoded) and decoded[-1][2]==bits.n
    assert bits.n==fixture['payload_bits'] and (1<<bits.n)+int.from_bytes(bits.data,'little')==fixture['buf'] and trace==fixture['expected_trace']
    rows.append({'fixture':fixture['label'],'nodes':len(trace),'rank_bits':bits.n,'sentinel_nat':fixture['buf'],'same_tree_old_exact_varint_unsplit_bits':old_exact_varint_bits[0],'old_grid_bits_if_quantized':old_grid_bits[0] if fixture['label']=='V9Eight' else None,'python_roundtrip':True,'all_original_and_new_strong_guards_pass':True,'all_child_lists_identical':True})
print(json.dumps({'replay_source_sha256':sha(Path(__file__)),'fixtures':rows},indent=2))
