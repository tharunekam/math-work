"""Validate a single finite research shard. Each retained square is independently reproduced in Python."""
import hashlib,json,math,os,subprocess,sys,tempfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def start():
    cfg=json.loads((ROOT/'domain.json').read_text());sid=int(sys.argv[1]);out=Path(sys.argv[2]).resolve();out.mkdir(exist_ok=True,parents=True)
    assert 0<=sid<4 and len(cfg['shards'])==4 and cfg['coefficient_max']==8192 and (cfg['input_min'],cfg['input_max'])==(4097,16384)
    ranges=cfg['shards'];assert ranges[0]['a_min']==1 and ranges[-1]['a_max']==8190 and all(l['a_max']+1==r['a_min'] for l,r in zip(ranges,ranges[1:]));s=ranges[sid]
    excluded=list(map(int,(ROOT/'exclude.txt').read_text().split()));assert excluded==sorted(set(excluded)) and len(excluded)==cfg['exclude_count'] and all(4097<=x<=16384 for x in excluded)
    xs=sorted(set(range(4097,16385))-set(excluded));assert len(xs)==cfg['input_count'];sm=sum(8192-a-1 for a in range(s['a_min'],s['a_max']+1));assert len(xs)*sm==s['planned_pair_probes']<=108000000000
    known={}
    for line in (ROOT/'known.tsv').read_text().splitlines():
        a,b,c,k,*points=map(int,line.split());assert 0<a<b<c<=8192 and math.gcd(a,b,c)==1 and len(points)==k and k>=3 and points==sorted(set(points)) and (a,b,c) not in known
        for x in points:
            v=(a*x+1)*(b*x+1)*(c*x+1);assert x>0 and math.isqrt(v)**2==v
        known[a,b,c]=set(points)
    assert len(known)==cfg['known_seed_triples'];receipt={'status':'incomplete','shard':sid,'a_min':s['a_min'],'a_max':s['a_max'],'workflow_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'domain_sha256':digest(ROOT/'domain.json'),'known_sha256':digest(ROOT/'known.tsv'),'exclude_sha256':digest(ROOT/'exclude.txt'),'planned_pair_probes':s['planned_pair_probes'],'limitations':'Finite primitive triples and the listed new x window. Pre-existing positive inputs merged only for marked exact coefficient triples. New unseeded triples retained at three or more hits in the new domain. Native time and key limits are measured at input-row boundaries.'};r=out/'shard.json';r.write_text(json.dumps(receipt,indent=2)+'\n')
    with tempfile.TemporaryDirectory(prefix='mo511399-rectangle-') as tmp:
        wd=Path(tmp);inp=wd/'inputs.txt';inp.write_text(''.join(f'{x}\n' for x in xs));exe=wd/'rectangle'
        subprocess.run(['g++','-O3','-march=native','-std=c++17',str(ROOT/'rectangle.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],timeout=45,check=True)
        try:
            with (wd/'models.tsv').open('wb') as models,(out/'native-stats.txt').open('wb') as stats:
                subprocess.run([str(exe),'8192',str(s['a_min']),str(s['a_max']),str(inp),str(ROOT/'known.tsv'),'3','750','5000000','108000000000'],timeout=785,stdout=models,stderr=stats,check=True)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            receipt['failure']=str(exc)[:500];r.write_text(json.dumps(receipt,indent=2)+'\n');raise
        stats=dict(x.split('=',1) for x in (out/'native-stats.txt').read_text().split());state=stats['status'];assert state in {'bounded_complete','partial_probe_cap','partial_distinct_key_cap','partial_time_cap'}
        processed=int(stats['processed']);assert int(stats['input_count'])==len(xs) and 0<=processed<=len(xs) and int(stats['last_x'])==(xs[processed-1] if processed else 0) and int(stats['probes'])==sm*processed
        assert (state=='bounded_complete')==(processed==len(xs));window=set(xs[:processed]);result=[];best=0;verified=set()
        if (wd/'models.tsv').stat().st_size>8*1024*1024:raise ValueError('retained output exceeds 8 MiB')
        for line in (wd/'models.tsv').read_text().splitlines():
            a,b,c,k,*pts=map(int,line.split());abc=(a,b,c);assert s['a_min']<=a<=s['a_max'] and a<b<c<=8192 and math.gcd(*abc)==1 and len(pts)==k and pts==sorted(set(pts)) and abc not in verified;verified.add(abc)
            old=known.get(abc,set());new=set(pts)-old;assert old<=set(pts) and new<=window and (bool(new) if old else len(new)>=3)
            yy=[]
            for x in pts:
                v=(a*x+1)*(b*x+1)*(c*x+1);y=math.isqrt(v);assert x>0 and y*y==v;yy.append(y)
            best=max(best,k);result.append({'coeffs':abc,'old_inputs':sorted(old),'new_inputs':sorted(new),'all_inputs':pts,'roots':yy})
        dest=out/'verified-models.json';encoded=(json.dumps(result,separators=(',',':'))+'\n').encode()
        if len(encoded)>8*1024*1024:raise ValueError('verified artifact exceeds 8 MiB')
        dest.write_bytes(encoded)
        receipt.update(status=state,stats=stats,verified_model_count=len(result),max_witness_count=best,model_sha256=digest(dest),native_stats_sha256=digest(out/'native-stats.txt'));r.write_text(json.dumps(receipt,indent=2)+'\n')
if __name__=='__main__':start()
