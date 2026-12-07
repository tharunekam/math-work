"""Cold independent replay of every final six-maximum obstruction."""
from pathlib import Path
from collections import Counter
import base64,hashlib,json,lzma,os,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent
def main():
    layouts=json.loads((ROOT/'layouts.json').read_text())
    for layout,(i,j) in zip(layouts[:8],[(0,11),(2,14),(7,9),(7,9),(1,13),(0,11),(0,12),(1,7)],strict=True):
        a,b=map(set,(layout['blocks'][i],layout['blocks'][j]))
        assert len(a)==len(b)==4 and a.isdisjoint(b)
    payload=lzma.decompress(base64.b64decode((ROOT/'physical-frontier.xz.b64').read_bytes()))
    saved={};i=0
    for v in json.loads((ROOT/'physical-frontier.json').read_text()):
        b=payload[i:i+v['bytes']];i+=v['bytes']
        assert hashlib.sha256(b).hexdigest()==v['sha256'];saved[v['path']]=b
    assert i==len(payload)
    boards=[list(map(int,row.split()))for row in saved['complete-double-cores.tsv'].splitlines()]
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp);i=0
        with open('all-pivot-boards.tsv','w')as out:
            for line in saved['pivot-domains.tsv'].splitlines():
                row,root,shape,*zs=map(int,line.split())
                data=boards[row];assert data[:2]==[root,shape]
                K=data[3:23];B=data[23:];marks=K+sorted(set(B)-set(K))
                for z in zs:print(i,z,len(marks),*marks,*B,file=out);i+=1
        assert i==1825
        subprocess.run(['c++','-std=c++17','-O2',str(ROOT/'screen-single-hosts.cpp'),'-o','single'],check=True)
        subprocess.run(['./single','all-pivot-boards.tsv','direct-stars.tsv','0','1824','-1','0'],check=True)
        assert hashlib.sha256(Path('direct-stars.tsv').read_bytes()).hexdigest()=='0ba268f16f18e99d97c40fb98948ec2f51add0a831ef604cdb1ff1e563559846'
        subprocess.run([sys.executable,str(ROOT/'verify-local-host.py')],check=True)
        receipt=Path('independent-local.jsonl').read_bytes()
        assert hashlib.sha256(receipt).hexdigest()=='8012b8a094a7fec9632fab9677549275b985bb0d021dedd35d4a05b84c622cb0'
        assert receipt==lzma.decompress(base64.b64decode((ROOT/'local-exclusions.xz.b64').read_bytes()))
        stats=Counter(tuple(json.loads(s)[3:5]) for s in receipt.splitlines())
        assert stats==Counter({(0,0):1815,(1,1):10});print('PASS 1825/1825: 1815 initially empty compulsory edges; 10 empty after one sound point-elimination round.')
if __name__=='__main__':main()
