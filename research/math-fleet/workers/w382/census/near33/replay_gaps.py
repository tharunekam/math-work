"""Recheck the original densely occupied 33-site windows against a following 45-site interval."""
import argparse,hashlib,io,json,subprocess,tarfile,tempfile
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('ranks',type=Path,help='audited Table20 capacity bytes')
    cli.add_argument('--cxx',default='c++')
    opts=cli.parse_args()
    base=Path(__file__).resolve().parent
    bundle=base/'gap-certificates.tar.xz'
    assert sha(bundle.read_bytes())=='603164fbcd18ba5d380e9ade1334d8c0e14c7637b6f82112f1c7ab7d1fc90b2c'
    assert sha(opts.ranks.read_bytes())=='e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
    sets={k:list(map(int,(base/f'{k}.tsv').read_text().splitlines())) for k in (18,19)}
    assert len(sets[18])==1070 and len(sets[19])==6
    assert all(x.bit_count()==k and x<1<<33 for k,ws in sets.items() for x in ws)
    receipt=json.loads((base/'gap-replay.json').read_bytes())
    conditions={'partial-seeds.tsv':(0,19,sets[18]+sets[19]),
                'gap0-upper17.tsv':(0,17,sets[18]),'gap0-upper18.tsv':(0,18,sets[18])}
    conditions.update({f'gap{g}-upper19.tsv':(g,19,sets[18]) for g in range(1,6)})
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        exe=work/'check'
        subprocess.run([opts.cxx,'-std=c++20','-O3',str(base/'check_gap.cpp'),'-o',str(exe)],check=True)
        files=[]
        with tarfile.open(bundle) as archive:
            assert set(archive.getnames())==set(conditions)|{'rank_geometry-tight.tsv'}
            for n,h in receipt['sha256'].items():
                raw=archive.extractfile(n).read();assert sha(raw)==h,n
                if n in conditions:
                    g,k,ws=conditions[n]
                    records=[(int(w),int(t)) for w,t,c in (l.split('\t') for l in raw.decode().splitlines())]
                    assert sorted(records)==sorted((w<<(12-g),k) for w in ws),n
                out=work/n;out.write_bytes(raw);files.append(out)
        subprocess.run([str(exe),str(opts.ranks.resolve()),*map(str,files)],check=True)
if __name__=='__main__':main()
