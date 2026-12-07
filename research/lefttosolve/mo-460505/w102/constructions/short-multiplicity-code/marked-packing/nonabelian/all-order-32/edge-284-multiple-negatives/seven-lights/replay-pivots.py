"""Replay all feasible pivot directions and their necessary host lines."""
import base64,hashlib,json,lzma,os,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def main():
    meta=json.loads((ROOT/'physical-frontier.json').read_text())
    blob=lzma.decompress(base64.b64decode((ROOT/'physical-frontier.xz.b64').read_bytes(),validate=False))
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work);offset=0
        for entry in meta:
            name=entry['path'];n=entry['bytes'];data=blob[offset:offset+n];offset+=n
            assert hashlib.sha256(data).hexdigest()==entry['sha256']
            Path(name).write_bytes(data)
        assert offset==len(blob)
        reps=json.loads(Path('board-orbits.json').read_text())
        Path('reps').write_text(''.join(str(r['row'])+'\n'for r in reps))
        for exe,args,expected in [('screen-pivots',['complete-double-cores.tsv','reps'],'pivot-domains.tsv'),('pivot-hosts',['complete-double-cores.tsv','pivot-domains.tsv'],'pivot-host-results.tsv')]:
            subprocess.run(['c++','-std=c++17','-O2',str(ROOT/(exe+'.cpp')),'-o',exe],check=True)
            subprocess.run(['./'+exe,*args,'fresh'],check=True)
            assert Path('fresh').read_bytes()==Path(expected).read_bytes()
        result=[list(map(int,s.split()))for s in Path('pivot-host-results.tsv').read_text().splitlines()]
        assert len(result)==1825
        assert sum(v[3]>=37 and v[4]>0 and v[5]>=148 for v in result)==1736
        print('PASS 5,792 boards, 1,825 first-stage pivots, 1,736 necessary pivot-host domains')
if __name__=='__main__':main()
