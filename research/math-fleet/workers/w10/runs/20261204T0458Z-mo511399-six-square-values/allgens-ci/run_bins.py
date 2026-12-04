"""Run two immutable public Cremona bins on a hosted runner. All research outputs are local artifacts."""
import hashlib,json,math,os,re,subprocess,sys,tempfile,time,urllib.request
from pathlib import Path
from cremona_generators import emit

ROOT=Path(__file__).resolve().parent
INPUTS=json.loads((ROOT/'inputs.json').read_text())
COMMIT='6fedd3ab463a70e52061ebc0b04832ad19fd2e01'

def process(row,output,workspace):
    if INPUTS['repository']!='JohnCremona/ecdata' or INPUTS['commit']!=COMMIT:
        raise ValueError('unexpected source')
    base=row['start'];file=f'allgens/allgens.{base:05d}-{base+9999:05d}'
    if file!=row['file'] or not re.fullmatch('[a-f0-9]{40}',row['git_blob']):
        raise ValueError('invalid immutable input record')
    url=f'https://raw.githubusercontent.com/JohnCremona/ecdata/{COMMIT}/{file}'
    cap=32*1024*1024;source=workspace/'data';size=0
    with urllib.request.urlopen(url,timeout=45) as response,source.open('wb') as destination:
        if response.status!=200 or response.geturl()!=url:raise ValueError('unexpected source response')
        if int(response.headers.get('Content-Length','0'))>cap:raise ValueError('declared source exceeds cap')
        while block:=response.read(131072):
            size+=len(block)
            if size>cap:raise ValueError('source exceeds cap')
            destination.write(block)
    blob=hashlib.sha1(f'blob {size}\0'.encode());sha=hashlib.sha256()
    with source.open('rb') as stream:
        while block:=stream.read(131072):blob.update(block);sha.update(block)
    if blob.hexdigest()!=row['git_blob']:raise ValueError('Git blob identity differs from pinned manifest')
    scratch=workspace/'parsed.json'
    with source.open('rb') as stream:emit(stream,scratch,'9-2-240',4)
    report=json.loads(scratch.read_text())
    if sha.hexdigest()!=report['content_sha256']:raise ValueError('parser digest mismatch')
    for item in report['found']:
        a,b,c=item['coeffs'];xs=item['x'];checks=[]
        if not 0<a<b<c or len(xs)<4 or len(set(xs))!=len(xs):raise ValueError('invalid candidate set')
        for x in xs:
            n=math.prod(A*x+1 for A in (a,b,c));y=math.isqrt(n)
            if x<=0 or y*y!=n:raise ValueError('invalid candidate square')
            checks.append(y)
        item['square_roots']=checks
    report.update(file=file,git_blob=blob.hexdigest(),source_bytes=size,workflow_commit=os.environ['GITHUB_SHA'],run_id=os.environ['GITHUB_RUN_ID'],run_attempt=os.environ['GITHUB_RUN_ATTEMPT'],complete_for_bounded_search=not report['counts'].get('capped',0))
    data=(json.dumps(report,indent=2)+'\n').encode()
    if len(data)>8*1024*1024:raise ValueError('result exceeds review artifact cap')
    output.write_bytes(data)

def main():
    if len(sys.argv)==5 and sys.argv[1]=='bin':
        row=INPUTS['remaining'][int(sys.argv[2])];process(row,Path(sys.argv[3]),Path(sys.argv[4]));return
    shard=int(sys.argv[1]);out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
    remaining=INPUTS['remaining'];assert len(remaining)==48 and [r['start'] for r in remaining]==list(range(20000,500000,10000)) and 0<=shard<24
    state={'shard':shard,'workflow_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'source_commit':COMMIT,'status':'incomplete','bins':[]}
    receipt=out/'shard.json';receipt.write_text(json.dumps(state,indent=2)+'\n')
    for i in (2*shard,2*shard+1):
        base=remaining[i]['start'];result=out/f'bin-{base}.json';started=time.monotonic()
        try:
            with tempfile.TemporaryDirectory(prefix='mo511399-bin-') as work:
                subprocess.run([sys.executable,__file__,'bin',str(i),str(result),work],timeout=900,check=True)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            state['bins'].append({'start':base,'status':'incomplete','failure':str(exc)[:500]});receipt.write_text(json.dumps(state,indent=2)+'\n');raise
        b=result.read_bytes();row=json.loads(b);state['bins'].append({'start':base,'status':'bounded_complete' if row['complete_for_bounded_search'] else 'partial_normalization_cap','result_bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'seconds':round(time.monotonic()-started,3)});receipt.write_text(json.dumps(state,indent=2)+'\n')
    state['status']='bounded_complete' if all(r['status']=='bounded_complete' for r in state['bins']) else 'partial_normalization_cap';receipt.write_text(json.dumps(state,indent=2)+'\n')

if __name__=='__main__':main()
