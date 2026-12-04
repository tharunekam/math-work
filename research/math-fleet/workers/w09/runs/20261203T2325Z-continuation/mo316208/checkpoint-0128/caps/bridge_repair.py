from bridge_cap import *
import argparse
p=argparse.ArgumentParser();p.add_argument('Cs',type=int,nargs='+');p.add_argument('--seconds',type=int,default=12);p.add_argument('--seed',type=int,default=1);p.add_argument('--r',type=int,default=28);p.add_argument('--arity',type=int,default=5);p.add_argument('--log',required=True);args=p.parse_args()
lib=tile_library(args.r,args.arity)
for C in args.Cs:
 for parity in (0,1):
    rows,hub,lb,im,n=make_rows(C,parity,lib)
    text=[f'{n} {len(rows)} {args.seconds} {args.seed}']+[' '.join(map(str,[len(cs),*(x-1 for x in cs)]))for cs,es in rows]
    out=subprocess.run([str(HERE/'bridge-repair')],input='\n'.join(text)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
    status,it,best=out[0].split();rec=dict(C=C,parity=parity,rows=len(rows),seed=args.seed,status=status,iterations=int(it),remaining_slots=int(best))
    if status=='SAT':
        selected=[rows[int(i)] for i in out[1].split()]
        aes=[e for _,es in selected for e in es];src=next(b for a,b in aes if a==hub);snk=next(a for a,b in aes if b==hub)
        de=lambda x:x if x<lb else lb-x
        es=[(de(a),de(b)) for a,b in aes if hub not in (a,b) and (a,b) not in im]
        if src!=snk:
            exact_verify(C,es,src,snk)
            try:ports=strand_map(C,es,src,snk)
            except AssertionError:ports=None
            po=HERE/f'bridge-repair-{C}-{parity}-{args.seed}.json';po.write_text(json.dumps(dict(C=C,source=src,sink=snk,edges=es,ports=ports),indent=2)+'\n')
            rec.update(witness=str(po),cyclefree=bool(ports))
    line=json.dumps(rec);print(line,flush=True)
    with open(args.log,'a')as o:print(line,file=o)
    if rec.get('cyclefree'):sys.exit(0)
