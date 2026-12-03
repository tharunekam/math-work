from pathlib import Path
import subprocess,json,resource,time,datetime,argparse
root=Path('/workspace/scratch/4b675341ef51')
out=root/'progress/resume-20261130T0402/erdos-charge-stage'
p=argparse.ArgumentParser()
p.add_argument('--label', default='build-imports')
p.add_argument('--timeout', type=int, default=1200,
               help='Standalone dependency preparation only; does not change tools/check.sh')
args=p.parse_args()
if args.timeout < 1:
    p.error('--timeout must be positive')
cmd=['bash',str(root/'parallel-system/tools/runtime_lock.sh'),'exclusive',str(root/'lean-runtime'),'--','bash',str(out/'build_imports.sh'),str(args.timeout)]
start=time.monotonic()
when=datetime.datetime.now(datetime.timezone.utc).isoformat()
with (out/(args.label+'.log')).open('w') as log:
    proc=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
result={'command':cmd,'purpose':'standalone dependency preparation','preparation_timeout_seconds':args.timeout,'official_checker_modified':False,'started_at':when,'ended_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':round(time.monotonic()-start,3),'exit_code':proc.returncode,'peak_child_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
(out/(args.label+'.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
