"""Rebuild the hereditary nonfork-hole census from five vertices."""
import concurrent.futures, gzip, hashlib, importlib.util, json, os, re, subprocess, sys
from pathlib import Path
import hereditary, prelude

R=Path(__file__).resolve().parent
def run(argv,**kw):
    return subprocess.run(argv,cwd=R,capture_output=True,check=True,**kw)
def sha(data):return hashlib.sha256(data).hexdigest()

def link73(words):
    (R/'all9.txt').write_bytes(words)
    gen=subprocess.Popen([str(R/'enumerate-stream'),'9','73',str(2**64-1),str(R/'all9.txt'),'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    result=run([str(R/'unique'),'10'],stdin=gen.stdout)
    gen.stdout.close(); msg=gen.stderr.read().decode(); assert gen.wait()==0
    assert re.search(r'parents=1365 nodes=14161382 pruned=3084937 links=394666 complete=1',msg)
    assert result.stderr.startswith(b'words=394666 types=71486 ')
    return result.stdout

def holes(n,raw,expected):
    result=run([str(R/'joint-filter'),str(n),'0','11'],input=raw)
    assert result.stdout.count(b'\n')==expected
    return result.stdout

def stage(n,target,word_data,expected):
    folder=R/f'h{n+1}e{target}';folder.mkdir(exist_ok=True)
    records=[json.loads(l) for l in (R/f'order{n+1}.jsonl').read_text().splitlines()]
    words=word_data.decode().splitlines()
    assert [i for r in records for i in range(r['start'],r['start']+r['count'])]==list(range(len(words)))
    work=[(n,target,r['start'],words[r['start']:r['start']+r['count']]) for r in records]
    output=folder/'types.txt'
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv('JOBS','3'))) as pool,output.open('wb') as fp:
        proc=subprocess.Popen([str(R/'unique'),str(n+1)],stdin=subprocess.PIPE,stdout=fp,stderr=subprocess.PIPE)
        for actual,reference in zip(pool.map(hereditary.one,work),records,strict=True):
            assert actual==reference
            shard=folder/f"{reference['start']:07}.gz"; b=gzip.decompress(shard.read_bytes())
            assert b.count(b'\n')==reference['accepted'] and sha(b)==reference['accepted_sha256']
            proc.stdin.write(b);shard.unlink()
        proc.stdin.close();msg=proc.stderr.read().decode();assert proc.wait()==0
    result=output.read_bytes();output.unlink()
    assert result.count(b'\n')==expected['types'] and sha(result)==expected['sha256']
    print(json.dumps(dict(order=n+1,edges=target,parents=len(words),ordinary_nodes=sum(r['nodes'] for r in records),labelled=sum(r['links'] for r in records),accepted=sum(r['accepted'] for r in records),types=expected['types'])),flush=True)
    return result

def main():
    meta=json.loads((R/'manifest.json').read_text())
    for name,oid in meta['blobs'].items():
        b=(R/name).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid
    for cc,flag,files,name in [('CC','-std=c11',['enumerate.c','emit.c'],'enumerate'),('CXX','-std=c++17',['unique.cpp'],'unique')]:
        run([os.getenv(cc,'cc' if cc=='CC' else 'c++'),flag,'-O3',*files,'-o',name])
    spec=importlib.util.spec_from_file_location('stream',R/'stream-search.py')
    stream=importlib.util.module_from_spec(spec);spec.loader.exec_module(stream);stream.setup()
    run([sys.executable,'make-joint.py']); run([os.getenv('CC','cc'),'-std=c11','-O3','joint-filter.c','-o','joint-filter'])
    assert json.loads(run([sys.executable,'prelude.py']).stdout)==json.loads((R/'prelude-check.json').read_text())
    print('All reference rosters from orders five through twelve matched by exact isomorphism.',flush=True)
    data=prelude.cited()
    def given(n,counts):return prelude.asraw([w for e in counts for w in data[f's{n}e{e}']])
    ins10=holes(10,link73(given(9,[52,53,54])),70718)+holes(10,given(10,[74,75]),1172)
    ins11=holes(11,given(11,[101,102]),2569)+stage(10,100,ins10,meta['stages']['11'])
    high12=holes(12,given(12,[134,135,136]),48);(R/'high12-h11.txt').write_bytes(high12)
    ins12=high12+stage(11,133,ins11,meta['stages']['12']);(R/'source12-expanded.txt').write_bytes(ins12)
    assert not stage(12,172,ins12,meta['stages']['13'])
    terminal=json.loads(run([sys.executable,'terminal-independent.py']).stdout)
    assert terminal==json.loads((R/'terminal-independent.json').read_text())
    print('The independent direction solver excluded every thirteen-point candidate at 172 through 176 ordinary edges.',flush=True)
    bound=171
    for n in [14,15,16]:bound=bound*n//(n-3)
    assert bound==333 and 560-334-(11*15+5*10)==11
    print('No sixteen-point template has 334 ordinary triples and 91 directed pairs.',flush=True)
if __name__=='__main__':main()
