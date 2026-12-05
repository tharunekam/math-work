"""Test actual GitHub pull-request head trees for a direct proof, any alternative reduction, or a W113 descendant."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess

ROOT='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1'
def git(repo,*args):
    return subprocess.check_output(['git','-C',str(repo),*args],timeout=420)
def scan(repo,head):
    out={}
    for kind in ('proofs','reductions'):
        tree=git(repo,'rev-parse',head+':'+kind).decode().strip()
        listing=git(repo,'ls-tree','-z',tree)
        matches={}
        for line in listing.split(b'\0'):
            if not line:continue
            meta,leaf=line.split(b'\t');n=leaf.decode()
            if n==ROOT+'.lean' or n.startswith(ROOT+'.'):
                matches[kind+'/'+n]=meta.split()[2].decode()
        out[kind]={'tree':tree,'matches':matches}
    return out
def main(queryfile,repo,out):
    d=json.loads(queryfile.read_bytes());ids=sorted(map(int,d['issues']))
    assert ids and all(not q['incomplete'] and len(q['prs'])==q['total'] for q in d['queries'])
    refs={n:'refs/w113-filing/pr-'+str(n) for n in ids}
    for off in range(0,len(ids),20):
        subset=ids[off:off+20]
        git(repo,'fetch','--quiet','--no-tags','--no-write-fetch-head','--depth=1','--filter=blob:none',
            'upstream',*['+refs/pull/'+str(n)+'/head:'+refs[n] for n in subset])
    found={}
    for n in ids:
        head=git(repo,'rev-parse',refs[n]).decode().strip()
        found[str(n)]={'head':head,'family':scan(repo,head)}
        out.write_text(json.dumps({'complete':False,'heads':found},indent=2)+'\n')
    main_sha=git(repo,'ls-remote','upstream','refs/heads/main').decode().split()[0]
    git(repo,'fetch','--no-tags','--no-write-fetch-head','--depth=1','--filter=blob:none','upstream',main_sha)
    main_scan=scan(repo,main_sha)
    report={'query_file_sha256':hashlib.sha256(queryfile.read_bytes()).hexdigest(),'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'root':ROOT,'upstream_main':main_sha,'upstream_family':main_scan,'matching_indexed_prs_inspected':len(found),'heads':found,
        'search_scope':'Every returned open Erdos128 issue-search PR and every Erdos128 PR returned as merged since 2026-12-04; changed files from a batch with no indexed mention of Erdos128 are outside this search.','complete':True}
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'head_count':len(found),'upstream':main_sha,'matching_heads':[n for n,r in found.items() if any(s['matches'] for s in r['family'].values())],
        'on_main':{k:v['matches'] for k,v in main_scan.items()}}),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('queries',type=Path);a.add_argument('repo',type=Path);a.add_argument('out',type=Path)
    args=a.parse_args();main(args.queries,args.repo,args.out)
