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

def holes(n,raw,expected=None):
    result=run([str(R/'joint-filter'),str(n),str(max(0,n*(n-1)//2-30)),'16'],input=raw)
    assert expected is None or result.stdout.count(b'\n')==expected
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
    for cc,flag,files,name in [('CC','-std=c11',['enumerate.c','emit.c'],'enumerate'),('CXX','-std=c++17',['unique.cpp'],'unique')]:
        run([os.getenv(cc,'cc' if cc=='CC' else 'c++'),flag,'-O3',*files,'-o',name])
    spec=importlib.util.spec_from_file_location('stream',R/'stream-search.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);module.setup()
    run([sys.executable,'make-joint.py']);run([os.getenv('CC','cc'),'-std=c11','-O3','-mpopcnt','joint-filter.c','-o','joint-filter'])
    assert json.loads(run([sys.executable,'prelude.py']).stdout)==json.loads((R/'prelude-check.json').read_text())
    data=prelude.cited()
    def given(n,counts):return prelude.asraw([w for e in counts for w in data[f's{n}e{e}']])
    ten=holes(10,link73(given(9,[52,53,54]))+given(10,[74,75]),72660)
    stage11=json.loads((R/'order11-summary.json').read_text())
    eleven=holes(11,given(11,[101,102]),2772)+stage(10,100,ten,stage11)
    stage12=json.loads((R/'order12-summary.json').read_text())
    twelve=holes(12,given(12,[134,135,136]),4914)+stage(11,133,eleven,stage12)
    assert twelve.count(b'\n')==229656
    print('Complete H<=16 input roster for the 13-point E172 layer',sha(twelve),flush=True)

    assert sha(twelve)=='3d66a635eb254930f150b7e0bf7ad69987bc2363a948ccd0ba40d8fd44241405'
    ordinary=stage(12,172,twelve,json.loads((R/'order13-summary.json').read_text()))
    assert ordinary==gzip.decompress((R/'ordinary172-h16.txt.gz').read_bytes())
    lines=[]
    for h in (14,15):
        proc=run([str(R/'joint-filter'),'13','48',str(h)],input=ordinary)
        want=b'' if h==14 else gzip.decompress((R/'ordinary172-h15.txt.gz').read_bytes())
        assert proc.stdout==want
        lines.append('hole '+str(h)+' '+proc.stderr.decode().strip()+' roster_sha256 '+sha(want))
    assert lines==(R/'order13-holes.log').read_text().splitlines()
    print('\n'.join(lines),flush=True)
if __name__=='__main__':main()
