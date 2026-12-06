"""Retire only queued W843 duplicate runs whose complete compiler inputs match a retained run."""
from pathlib import Path
from hashlib import sha256
import argparse, json, os, subprocess

WORK = 'research/math-fleet/workers/w843/'
REPO = 'tharunekam/math-work'
BRANCH = 'research/math-fleet/w843'

def git(repo,*args):return subprocess.check_output(['git','-C',str(repo),*args])
def compiled_inputs(repo,head,row):
    result={}
    for entry in git(repo,'ls-tree','-r','-z',head,'--',row['workflow'],*row['inputs']).split(b'\0'):
        if not entry:continue
        meta,path=entry.split(b'\t',1);path=path.decode()
        if path in row['receipt_files']:continue
        result[path]=meta.decode()
    if row['workflow'] not in result:raise ValueError('Workflow absent in exact source tree')
    return result

def fingerprint(rows):
    return sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def api(route,*args):
    command=['gh','api',f'repos/{REPO}/actions/runs/{route}',*args]
    raw=subprocess.check_output(command)
    return json.loads(raw) if raw else None

def verify_run(info,head,row):
    if (info['repository']['full_name']!=REPO or info['head_repository']['full_name']!=REPO
            or info['head_branch']!=BRANCH or info['head_sha']!=head or info['path']!=row['workflow']
            or info['event']!='push' or info['run_attempt']!=1):
        raise ValueError('Workflow identity differs from the registered W843 duplicate')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo',type=Path);parser.add_argument('plan',type=Path)
    parser.add_argument('--apply',action='store_true')
    args=parser.parse_args()
    if args.apply and (os.environ.get('GITHUB_REPOSITORY')!=REPO or os.environ.get('GITHUB_REF_NAME')!=BRANCH):
        raise ValueError('This cleanup is scoped to the W843 worker branch')
    plan=json.loads(args.plan.read_text())
    for row in plan:
        old=compiled_inputs(args.repo,row['retained_head'],row)
        new=compiled_inputs(args.repo,row['duplicate_head'],row)
        assert old==new and fingerprint(old)==row['fingerprint'] and len(old)==row['input_count']
        report={'retained_run':row['retained_run'],'duplicate_run':row['duplicate_run'],'verified_input_files':len(old),'sha256':fingerprint(old)}
        if args.apply:
            keep=api(row['retained_run']);duplicate=api(row['duplicate_run'])
            verify_run(keep,row['retained_head'],row);verify_run(duplicate,row['duplicate_head'],row)
            if duplicate['status']=='queued' and (keep['status'] in ('queued','in_progress') or keep['conclusion']=='success'):
                api(str(row['duplicate_run'])+'/cancel','--method','POST')
                report['action']='ordinary cancel requested for identical queued run'
            else:report['action']='already running, already finished, or retained check unavailable'
        print(json.dumps(report,sort_keys=True),flush=True)

if __name__=='__main__':main()
