import argparse,json,pathlib,subprocess,time
from search_cap import verify,tile_library,HERE
p=argparse.ArgumentParser();p.add_argument('--forced',action='store_true');p.add_argument('--offset',type=int,default=0);p.add_argument('--r',nargs='+',required=True,type=int);p.add_argument('--k',default=5,type=int);p.add_argument('--full-even');p.add_argument('--seed',default=1,type=int);p.add_argument('--cap',type=int,default=1400000);p.add_argument('--seconds',type=int,default=15);p.add_argument('--window',type=int,default=24);p.add_argument('--log',required=True);args=p.parse_args()
full=json.load(open(args.full_even))if args.full_even else tile_library(max(args.r),args.k)
odd=tile_library(min(63,2*max(args.r)+1),args.k,True)
for r in args.r:
 even=[t for t in full if abs(t[-1])<=r]
 odds=[] if args.forced else [t for t in odd if abs(t[-1])<=2*r+1]
 h=[len(even)+len(odds),args.seed,args.cap,args.seconds,480,args.offset+1,1,args.window]
 msg='\n'.join(' '.join(map(str,z)) for z in [h,*[[len(t),*t]for t in even],*[[-len(t),*t]for t in odds]])+'\n'
 start=time.monotonic()
 result=subprocess.run([str(HERE/('forced-frontier' if args.forced else 'half-frontier'))],input=msg,text=True,capture_output=True,check=True).stdout.splitlines()
 rec=dict(r=r,k=args.k,full_even=args.full_even,seed=args.seed,forced=args.forced,offset=args.offset,window=args.window,result=result[0],seconds=round(time.monotonic()-start,3))
 if result[0].startswith('SAT'):
  C=int(result[0].split()[1]);edges=[list(map(int,q.split()))for q in result[1:]]
  verify(C,edges);(HERE/('candidate-'+str(C)+'.json')).write_text(json.dumps({'C':C,'edges':edges},indent=2)+'\n')
 s=json.dumps(rec);print(s,flush=True)
 with open(args.log,'a')as f:print(s,file=f)
