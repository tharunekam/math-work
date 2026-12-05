"""Read-only hosted per-pair job. Output is confined to a newly provided artifact directory."""
import argparse,gzip,hashlib,itertools,json,math,os,shutil,subprocess,sys,tempfile,time
from collections import Counter,defaultdict
from pathlib import Path
import sympy
from enumerate_anchors import HERE,PAIRS,run,coefficient_set,kernel
from deep import project

LO=10**11+1;HI=10**24;SMALL=10**6;DEEP=10**100;MANDATORY=10**18
CONTROLS={
    (1,8):(28440881,[1,666,609960,3555109,20720703]),
    (1,5):(26,[1,4,24,97,17480760]),
    (3,19):(7858099,[8,101,161,97921,137861]),
    (5,24):(3749,[1,7,31,145,3432])}


def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,v):p.write_text(json.dumps(v,indent=2)+'\n')


def screen(exe,a,b,models,X):
    result=subprocess.run([str(exe),str(a),str(b),str(X)],input=''.join(f'{c}\n' for c in models),
                          text=True,capture_output=True,check=True)
    rows=[json.loads(l) for l in result.stdout.splitlines()]
    assert [r[0] for r in rows]==models
    for c,marks,_ in rows:
        assert sorted({x for x,y in marks})==[x for x,y in marks]
        assert all(1<=x<=X and y>0 and y*y==math.prod(1+t*x for t in (a,b,c)) for x,y in marks)
    return rows


def control(a,b,exe):
    c,marks=CONTROLS[a,b]
    r,s=marks[:2];kr=kernel((1+a*r)*(1+b*r));ks=kernel((1+a*s)*(1+b*s))
    assert coefficient_set(a,b,r,s,kr,ks,c,c)[1]==[c]
    out=screen(exe,a,b,[c],SMALL)[0]
    assert [x for x,y in out[1]]==[x for x in marks if x<=SMALL]
    deep=project(a,b,c,DEEP)
    assert [x for x,y in deep['marks']]==marks
    return dict(abc=[a,b,c],inverse_anchors=[r,s],support_result=out,deep_result=deep)


def smallbox(a,b,exe):
    lo=b+1;hi=4096;start=5;last=32;X=512
    direct={};refs=defaultdict(list)
    for c in range(lo,hi+1):
        xs=[]
        for x in range(start,last+1):
            F=(1+a*x)*(1+b*x)*(1+c*x)
            if math.isqrt(F)**2==F:xs.append(x)
        for pair in itertools.combinations(xs,2):refs[pair].append(c)
        if len(xs)>=2:direct[c]=xs
    ks={r:kernel((1+a*r)*(1+b*r)) for r in range(start,last+1)}
    for r,s in itertools.combinations(ks,2):
        assert coefficient_set(a,b,r,s,ks[r],ks[s],lo,hi)[1]==refs[r,s]
    for c,pts,_ in screen(exe,a,b,sorted(direct),X):
        expect=[]
        for x in range(1,X+1):
            F=math.prod(1+t*x for t in (a,b,c));y=math.isqrt(F)
            if y*y==F:expect.append([x,y])
        assert pts==expect
    return dict(coefficient_range=[lo,hi],anchor_range=[start,last],pairs_checked=math.comb(last-start+1,2),
                direct_distinct_models=len(direct),screen_exhaustive_through=X)


def compile_screen(work):
    p=work/'support'
    subprocess.run(['g++','-O3','-std=c++17',str(HERE/'support.cpp'),'-lgmpxx','-lgmp','-o',str(p)],check=True)
    return p


def deep_receipts(a,b,rows,out):
    mandatory=0;skips=Counter();hist=Counter();six=[]
    journal=out/'deep-journal.jsonl'
    with journal.open('w',buffering=1) as fp:
        for c,pts,_ in rows:
            required=c<=MANDATORY
            if not required and len(pts)<3:
                rr=dict(abc=[a,b,c],status='larger_with_only_two_small_marks')
            else:
                try:rr=project(a,b,c,DEEP,None if required else 65536)
                except ArithmeticError:
                    if required:raise
                    rr=dict(abc=[a,b,c],status='incomplete_high_factor_certificate')
                if rr['status']=='completed':
                    assert [list(z) for z in rr['marks'] if z[0]<=SMALL]==pts
                    hist[len(rr['marks'])]+=1
                    if required:mandatory+=1
                    if len(rr['marks'])>=6:six.append(dict(abc=[a,b,c],marks=rr['marks']))
            if rr['status']!='completed':skips[rr['status']]+=1
            print(json.dumps(rr,separators=(',',':')),file=fp)
    assert mandatory==sum(c<=MANDATORY for c,_,_ in rows)
    with journal.open('rb') as src,gzip.open(out/'deep.jsonl.gz','wb',compresslevel=6) as dst:shutil.copyfileobj(src,dst)
    journal.unlink()
    return dict(required_complete=mandatory,deep_histogram=hist,other_status=skips,six=six)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['preflight','production'])
    p.add_argument('--pair',required=True,choices=['1-8','1-5','3-19','5-24','all'])
    p.add_argument('--out',required=True,type=Path)
    args=p.parse_args()
    if args.mode=='production' and args.pair=='all':p.error('one coefficient pair per production job')
    args.out.mkdir(parents=True,exist_ok=True)
    if list(args.out.iterdir()):p.error('choose an empty output directory')
    out=args.out.resolve()
    hashes={}
    for line in (HERE/'SOURCE.sha256').read_text().splitlines():
        h,path=line.split('  ');assert digest(HERE/path)==h;hashes[path]=h
    assert sympy.__version__=='1.14.0'
    token=os.environ.get('GITHUB_SHA','')
    write(out/'request.json',dict(mode=args.mode,pair=args.pair,event_commit=token or None,source_sha256=hashes,
            sympy=sympy.__version__,c_closed=[LO,HI],x_small=SMALL,x_deep=DEEP,deep_all_c_through=MANDATORY,
            optional_high_class_limit=65536))
    with tempfile.TemporaryDirectory() as tmp:
        exe=compile_screen(Path(tmp))
        pairs=PAIRS if args.pair=='all' else [tuple(map(int,args.pair.split('-')))]
        preflight=[]
        for a,b in pairs:preflight.append(dict(pair=[a,b],control=control(a,b,exe),direct=smallbox(a,b,exe)))
        write(out/'preflight.json',preflight)
        if args.mode=='production':
            records,stats=run(a,b,5,256,LO,HI,out)
            assert stats['anchor_pair_checks']==math.comb(252,2)
            write(out/'inverse-summary.json',stats)
            rows=screen(exe,a,b,[c for c,xs in records],SMALL)
            with gzip.open(out/'support.jsonl.gz','wt',compresslevel=6) as fp:
                for (co,xs),(c,pts,remaining) in zip(records,rows,strict=True):
                    assert co==c and [x for x,y in pts if 5<=x<=256]==xs
                    print(json.dumps([c,pts,remaining],separators=(',',':')),file=fp)
            tiny=Counter(len(pts) for c,pts,remaining in rows)
            deep=deep_receipts(a,b,rows,out)
            write(out/'summary.json',dict(status='completed',inverse=stats,exact_small_histogram=tiny,deep=deep))
    (out/'SHA256SUMS').write_text(''.join(digest(v)+'  '+v.name+'\n' for v in sorted(out.iterdir()) if v.is_file()))
    print(json.dumps(dict(status='completed',mode=args.mode,pair=args.pair,output_hash=digest(out/'SHA256SUMS'))))
if __name__=='__main__':main()
