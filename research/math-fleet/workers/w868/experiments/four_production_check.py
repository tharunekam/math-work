#!/usr/bin/env python3
"""Validate the frozen 14,664-row plan before launching any quarter's compiler."""
import argparse, hashlib, importlib.util, json, os, subprocess
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = 'research/math-fleet/workers/w868/experiments'
COVER = 'research/lefttosolve/Erdos595.erdos_595/w868/cover-nine'
PLAN = '988db07e54f772ef27517e108f1f06b1b3c177c2092f4fff8b8a643d11b59206'
CUTS = (0,3137,6875,10776,14664)
RUNS = {
    47775900383: ('3360bd1f3c8746c9398cfdb76ba936a53941ca13',
                  {'left':146482975371,'right':146482975095,'join':146581516142}),
    47775786337: ('1cb4b896d2bd4d5865ce5c0ca19fa3052c9f152b',
                  {'largest-core':146482607591,'representative-batch':146482607992}),
}
def need(v,why):
    if not v: raise ValueError(why)
def sha(x):return hashlib.sha256(x).hexdigest()
def get(path):
    req=Request('https://api.github.com/repos/tharunekam/math-work/'+path,
                headers={'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28',
                         'User-Agent':'w868-finite-proof-preflight','Authorization':'Bearer '+os.environ['GH_TOKEN']})
    with urlopen(req,timeout=45) as r: return json.load(r)
def main():
    a=argparse.ArgumentParser();a.add_argument('--evidence',type=Path,required=True);a.add_argument('--github-gates',action='store_true')
    args=a.parse_args()
    root=args.evidence.resolve()
    # Source provenance is checked before executing the imported dependency.
    paths=[ROOT+'/nine_word_shards.py',ROOT+'/nine_word_plan.py',ROOT+'/nine_word_campaign.py',
           ROOT+'/four_production_check.py',COVER+'/positive-two-shard-plan.json']
    head=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
    files={}
    for rel in paths:
        b=(root/rel).read_bytes()
        need(b==subprocess.check_output(['git','-C',str(root),'show','HEAD:'+rel]),'Uncommitted prerequisite '+rel)
        files[rel]=sha(b)
    need(files[paths[-1]]==PLAN,'Unexpected frozen interval plan')
    spec=importlib.util.spec_from_file_location('shard',root/paths[0]);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    need(m.PRESETS['production-four']==CUTS and m.PRESETS['production']==(0,6875,14664),'Unexpected production roots')
    need(m.CAMPAIGN==files[paths[2]] and m.PLANNER==files[paths[1]] and m.PLAN==PLAN,'Generator/plan SHA mismatch')
    rows=json.loads((root/paths[-1]).read_bytes())['intervals']
    position=0;bounds={0};counts=[]
    for r in rows:
        need(r['start']==position and 1<=r['count']<=32 and r['stop']-r['start']==r['count'],'Batch gap/overlap')
        position=r['stop'];bounds.add(position)
    need(position==14664 and len(rows)==573 and all(v in bounds for v in CUTS),'Wrong complete numerical coverage')
    quarters=[]
    for i,label in enumerate(m.side_labels('production-four')):
        lo,hi=CUTS[i:i+2]
        subset=[z for z in rows if lo<=z['start']<z['stop']<=hi]
        need(subset[0]['start']==lo and subset[-1]['stop']==hi,'Wrong quarter section')
        need(m.expect_root('production-four',label)=={'start':lo,'stop':hi,
             'module':f'W868Draft.NineShard{lo}To{hi}','theorem':f'W868.NineMasks.Shards.checked_{lo}_{hi}',
             'type':m.contract(lo,hi)},'Quarter interface mismatch')
        counts.append(len(subset));quarters.append(m.expect_root('production-four',label))
    need(counts==[154,146,138,135],'Wrong batch counts in real frozen quarters')
    # Exercise the same declaration generator with actual production root contracts.
    halves=[];lease={}
    for i in (0,2):
        left,right=quarters[i:i+2];lo,hi=left['start'],right['stop']
        n=f'checked_{lo}_{hi}'; ns='W868.NineMasks.QuarterHalves'
        middle={'start':lo,'stop':hi,'module':f'W868Draft.NineQuarterHalf{lo}To{hi}','theorem':ns+'.'+n}
        code=m.branch_source(ns,n,lo,hi,left,right);lease[middle['module']]=sha(code.encode());halves.append(middle)
    name,thm,code,legacy=m.join_source('production',*halves)
    need((name,thm)==('W868Draft.NinePositiveVerified','W868.NineMasks.all_cores'),'Wrong public theorem')
    lease[name]=sha(code.encode());lease['W868Draft.NineJoinOrdinaryProbe']=sha(legacy.encode())
    gate_results={}
    if args.github_gates:
        need(os.environ.get('GITHUB_REPOSITORY')=='tharunekam/math-work','Different GitHub repository')
        for rid,(expected,required) in RUNS.items():
            endpoint=f'actions/runs/{rid}/attempts/1'
            run=get(endpoint)
            need(run['head_sha']==expected and run['status']=='completed' and run['conclusion']=='success'
                 and run['run_attempt']==1,'Calibration or transfer not successful for original source')
            jobs=get(endpoint+'/jobs?per_page=100')['jobs'];byname={x['name']:x for x in jobs}
            for n,j in required.items():
                z=byname[n]
                need(z['id']==j and z['conclusion']=='success' and z['status']=='completed','Required job did not pass: '+n)
            gate_results[str(rid)]={'attempt':1,'source':expected,'jobs':required}
    print(json.dumps({'status':'SOURCE_PLAN_CHECKED','github_gates_checked':args.github_gates,'evidence_head':head,
            'required_files':files,'calibrations':gate_results,'quarters':quarters,'quarter_batch_counts':counts,
            'exact_reader_source_sha256':lease,'numeric_proof_complete':False},indent=2))
if __name__=='__main__':main()
