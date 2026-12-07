"""Every 334-edge deletion of every 405-edge extremizer fails the 88-arc test."""
import gzip,hashlib,itertools,json,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,check=True,capture_output=True,**kw)
def main():
    roster=gzip.decompress((R/'ordinary405.gz').read_bytes())
    assert hashlib.sha256(roster).hexdigest()=='6b9b6eb3149dc5cb9a24c4f1f4e3bd8ae161d9ccf91d709d0c6c9a02b7c74024'
    tris=list(itertools.combinations(range(17),3))
    keep=[[j for j,triple in enumerate(tris) if i not in triple] for i in range(17)]
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        run(['c++','-O3','-std=c++17',R/'unique.cpp','-o',d/'unique'])
        run(['cc','-O3','-std=c11',R/'joint-filter.c','-o',d/'joint'])
        with (d/'representatives').open('wb') as dst:
            u=subprocess.Popen([d/'unique','16'],stdin=subprocess.PIPE,stdout=dst,stderr=subprocess.PIPE)
            for word in roster.splitlines():
                assert len(word)==680 and word.count(b'1')==405
                for subset in keep:
                    parent=bytes(word[i] for i in subset)
                    if parent.count(b'1')==334:u.stdin.write(parent+b'\n')
            u.stdin.close();err=u.stderr.read();assert u.wait()==0
        assert err==(R/'del405-e334.unique').read_bytes()
        result=run([d/'joint','16','88','26'],input=(d/'representatives').read_bytes())
        assert not result.stdout and result.stderr==(R/'del405-e334-88.log').read_bytes()
        print(json.dumps(dict(extremizers=roster.count(b'\n'),normalization=err.decode().strip(),orientation=result.stderr.decode().strip())))
if __name__=='__main__':main()
