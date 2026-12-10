"""Instrument the independently checked H3 replay to measure cache-safe subtree segmentation.
Usage: python segment.py replay.py Candidate.lean [output.json]
No Lean acceptance is asserted. Input replay is checked by hash before execution.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter, defaultdict
import json, sys, time
replay=Path(sys.argv[1]); candidate=Path(sys.argv[2]); raw=candidate.read_bytes()
assert sha256(raw).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8'
s=replay.read_text(); assert sha256(replay.read_bytes()).hexdigest()=='587c14102f968b25cb9cf51847c277c5894676b064d20ff425083370f946ebb4'
s=s.replace('944677081cafb6f018a721350077fc05dde9f57ac9c85505421d32467629820a',sha256(raw).hexdigest())
# Expose a wrapper that records every preorder event and cache seal, preserving the original checker.
s=s[:s.index('t0=time.perf_counter();root=')]
env={'__name__':'__segmentation__'}; origargs=sys.argv; sys.argv=[str(replay),str(candidate)]; exec(compile(s,str(replay),'exec'),env); sys.argv=origargs
old=env['visit']; nodes=[]; events=[]; stack=[]; versions={}
def instrument(rows,marks,offset,depth):
    dest,tag,params,after=env['decode'](offset)
    i=len(nodes); n={'i':i,'board':(sum(r<<(22*j) for j,r in enumerate(rows)),marks),'offset':offset,'next':after,'depth':depth,'dest':dest,'tag':tag,'children':[]}
    nodes.append(n)
    if stack:nodes[stack[-1]]['children'].append(i)
    stack.append(i); n['event_start']=len(events);events.append(('enter',i,None))
    if tag=='reference':
        slot=params[0]; assert slot in versions
        events.append(('read',i,(slot,versions[slot])))
    out=old(rows,marks,offset,depth)
    if dest is not None:
        versions[dest]=i; events.append(('write',i,(dest,i)))
    events.append(('exit',i,None));n.update(end=len(nodes),after=out,event_end=len(events));assert stack.pop()==i
    return out
env['visit']=instrument
start=time.perf_counter(); N=21; root=tuple(((1<<(i-1)) if i>0 else 0)|((1<<(i+1)) if i+1<N else 0) for i in range(N))
last=instrument(root,0,0,1); assert len(nodes)==37540
assert all(n['end']>n['i'] for n in nodes)
# Partition into disjoint maximal subtrees <= B. The oversized skeleton is handled
# explicitly by its decode/cover/seal lemmas; no certificate branch is dropped.
def plan(B, detail=False):
    owner={}; chunks=[]; skeleton=[]
    def split(i):
        n=nodes[i]
        if n['end']-i<=B:
            j=len(chunks);chunks.append({'root':i,'end':n['end'],'offset':n['offset'],'after':n['after'],'fuel':129-n['depth'],'input':{},'output':{},'writes':{},'size':n['end']-i})
            for k in range(i,n['end']):assert k not in owner;owner[k]=j
        else:
            owner[i]=None;skeleton.append(i)
            for child in n['children']:split(child)
    split(0); assert len(owner)==len(nodes)
    # Full event replay on a cache restricted to read-before-write slots at each chunk entry.
    # Every external read must see the same most recent sealing event as the original.
    external=Counter(); skeleton_writes=set()
    for op,i,data in events:
        if data is None:continue
        slot,version=data; j=owner[i]
        if op=='write':
            if j is None:skeleton_writes.add(version)
            else:chunks[j]['writes'][slot]=version
        else:
            assert j is not None # skeleton nodes all have children
            c=chunks[j]
            if slot in c['writes']:assert c['writes'][slot]==version
            else:
                assert owner[version]!=j
                assert c['input'].setdefault(slot,version)==version
                external[version]+=1
                k=owner[version]
                if k is not None:chunks[k]['output'][slot]=version
    # A needed output must be the value still in the slot when its chunk ends;
    # overwritten intermediate slots cannot be exported as live cache entries.
    for c in chunks:
        for slot,version in c['output'].items():assert c['writes'][slot]==version
    # Replay all events again with isolated reduced cache maps, and transport only
    # the explicitly exported values, keeping the skeleton's seal events in order.
    exported={}; active={}; available={}; reads=0; closed=set()
    for op,i,data in events:
        j=owner[i]
        if op=='enter' and j is not None and i==chunks[j]['root']:
            c=chunks[j];active[j]={}
            for slot,ver in c['input'].items():
                assert available[slot]==ver and ver in closed
                active[j][slot]=ver
        elif op=='read':
            slot,ver=data;assert active[j][slot]==ver;reads+=1
        elif op=='write':
            slot,ver=data
            if j is None:available[slot]=ver;closed.add(ver)
            else:active[j][slot]=ver
        elif op=='exit' and j is not None and i==chunks[j]['root']:
            c=chunks[j]
            for slot,ver in c['output'].items():
                assert active[j][slot]==ver;available[slot]=ver;closed.add(ver)
            # Delete stale logical entries for slots overwritten but not exported.
            for slot in c['writes']:
                if slot not in c['output']:available.pop(slot,None)
            del active[j]
    assert not active and reads==env['stats']['reference']
    needed=set(external)|set(skeleton)|{c['root'] for c in chunks}
    boards={nodes[k]['board'] for k in needed}
    literal_bytes=sum(len(f'⟨21,0x{e:x},0x{m:x}⟩'.encode()) for e,m in boards)
    result={'budget':B,'chunks':len(chunks),'skeleton_nodes':len(skeleton),'max_chunk_nodes':max(c['size'] for c in chunks),'total_chunk_nodes':sum(c['size'] for c in chunks),'external_read_versions':len(external),'external_input_entries':sum(len(c['input']) for c in chunks),'exported_entries':sum(len(c['output']) for c in chunks),'max_input_cache':max(len(c['input']) for c in chunks),'max_export_cache':max(len(c['output']) for c in chunks),'distinct_board_literals':len(boards),'literal_bytes_only':literal_bytes,'remaining_source_budget':524288-len(raw),'references_replayed':reads,'coverage_ok':True}
    if detail:
        result['chunk_descriptors']=[{k:v for k,v in c.items() if k!='writes'} for c in chunks]
        result['skeleton_descriptors']=[{k:nodes[i][k] for k in ('i','board','offset','next','after','children','depth','dest','tag')} for i in skeleton]
        result['board_literals']={str(i):{'edges':hex(nodes[i]['board'][0]),'marks':hex(nodes[i]['board'][1])} for i in sorted(needed)}
    return result
results=[plan(b) for b in (250,500,1000,2000,4000,8000)]
result={'scope':'Numerically validated cache-liveness segmentation, not Lean verification','source_sha256':sha256(raw).hexdigest(),'nodes':len(nodes),'final_offset':last,'references':env['stats']['reference'],'results':results,'elapsed_seconds':round(time.perf_counter()-start,3),'exit_status':0}
print(json.dumps(result,indent=2))
if len(sys.argv)>3:
    result['recommended_plan']=plan(2000,True)
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+'\n')
