"""Work-weighted H3 segmentation from the pinned accepted-prefix source.
Usage: python weighted_repartition.py DIR ORIGINAL_CANDIDATE OUTPUT_DIR [budget]
DIR contains the existing segment.py, replay.py, compress.py, assemble.py.
The existing independent cache replay is unmodified except for measuring work
and selecting subtree boundaries. The generated Lean checker still checks all
local certificates; these are operation counts, not Lean runtime estimates.
"""
from pathlib import Path
from hashlib import sha256
import json, subprocess, sys
D=Path(sys.argv[1]).resolve(); src=Path(sys.argv[2]).resolve(); out=Path(sys.argv[3]).resolve(); budget=int(sys.argv[4]) if len(sys.argv)>4 else 200000
out.mkdir(parents=True,exist_ok=True)
def load(name,digest):
    p=D/name; raw=p.read_bytes(); assert sha256(raw).hexdigest()==digest,name; return raw.decode()
s=load('segment.py','bf109ccab2047403c36d45f97ffd9c0fc74d68ab881801fe8aff9bd37f4be24e')
s=s.replace('out=old(rows,marks,offset,depth)',"before=env['stats']['dfs_calls']; out=old(rows,marks,offset,depth); n['dfs']=env['stats']['dfs_calls']-before")
s=s.replace('def plan(B, detail=False):','def plan(B, detail=False, weighted=True):')
s=s.replace("if n['end']-i<=B:","if (64*(n['end']-i)+n['dfs'] if weighted else n['end']-i)<=B:")
s=s.replace("'size':n['end']-i}","'size':n['end']-i,'dfs':n['dfs'],'work':64*(n['end']-i)+n['dfs']}")
s=s.replace("'budget':B,'chunks'","'budget':B,'max_work':max(c['work'] for c in chunks),'max_dfs':max(c['dfs'] for c in chunks),'chunks'")
s=s.replace('results=[plan(b) for b in (250,500,1000,2000,4000,8000)]','results=[plan(b) for b in (80000,120000,160000,180000,200000,250000,300000,400000)]')
s=s.replace("result['recommended_plan']=plan(2000,True)","result['baseline']=plan(2000,False,False); result['recommended_plan']=plan(int(sys.argv[4]),True)")
(out/'segment-weighted.py').write_text(s)
def run(args):
    subprocess.run([sys.executable,*map(str,args)],check=True)
run([out/'segment-weighted.py',D/'replay.py',src,out/'plan.json',budget])
run([D/'compress.py',out/'plan.json',out/'boards.json'])
s=load('assemble.py','1307172ca1555dd6ab84fb8feeb334cc45c12ed597525cde07c534091fc6b680')
assert "assert plan['budget']==2000" in s
(out/'assemble-weighted.py').write_text(s.replace("assert plan['budget']==2000","assert plan['budget']>0"))
run([out/'assemble-weighted.py',src,out/'plan.json',out/'boards.json',out/'Expanded.lean'])
s=(out/'Expanded.lean').read_text(); start=s.index('private def checkpointPage'); end=s.index('\nend W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21',start)
block=s[start:end]; opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'; count=block.count(opts); assert count>0
# Factor the identical options in a local section, preserving values. Later
# registered theorem remains outside the section. No checker flags are changed.
block='section\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+block.replace(opts,'')+'\nend\n'
raw=(s[:start]+block+s[end:]).encode(); (out/'Candidate.lean').write_bytes(raw)
assert len(raw)<=524288
orig=src.read_text(); assert raw.decode().split('theorem OMA.solution',1)[1]==orig.split('theorem OMA.solution',1)[1]
p=json.loads((out/'plan.json').read_text()); b=p['baseline']; w=p['recommended_plan']; assert w['total_chunk_nodes']+w['skeleton_nodes']==37540 and w['references_replayed']==11969
assert w['max_work']<b['max_work'] and w['max_dfs']<b['max_dfs']
keys=['chunks','skeleton_nodes','max_chunk_nodes','max_work','max_dfs','references_replayed','coverage_ok']
r={'scope':'Numerical replay and candidate generation only, not Lean acceptance','budget':budget,'baseline':{k:b[k] for k in keys},'weighted':{k:w[k] for k in keys},'options_factored':count,'bytes':len(raw),'sha256':sha256(raw).hexdigest(),'exit_status':0}
(out/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
