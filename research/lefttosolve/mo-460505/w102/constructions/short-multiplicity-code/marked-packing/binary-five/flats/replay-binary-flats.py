"""Compare two independent enumerations of every possible flat and replay moment certificates."""
import argparse,hashlib,json,subprocess,sys,tempfile
from math import comb
from pathlib import Path
def main():
    p=argparse.ArgumentParser();p.add_argument('catalogue',type=Path);a=p.parse_args()
    raw=a.catalogue.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='55f954b1d186fa662f23b1c586e61e0556c7118a43b7db06d8720e1177b187ea':raise ValueError('wrong four-class catalogue')
    src=Path(__file__).resolve().parent;j=json.loads(raw)
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for f in ['enumerate-binary','binary-independent-halves']:
            subprocess.run(['g++','-std=c++17','-O3',str(src/(f+'.cpp')),'-o',str(work/f)],check=True)
        for c in j['GL_classes']:
            idx=c['id'];inp=' '.join(str(x) for row in c['binary_lines'] for x in [0,*row])+'\n'
            got=[subprocess.run([work/f],input=inp,check=True,text=True,capture_output=True) for f in ['enumerate-binary','binary-independent-halves']]
            primary=[int(z.split('/')[0]) for z in got[0].stderr.split()[2:]]
            independent=list(map(int,got[1].stderr.split()));assert primary==independent
            rosters=[sorted(map(int,s.stdout.split())) for s in got]
            assert rosters[0]==rosters[1] and len(set(rosters[0]))==len(rosters[0])
            print(json.dumps({'class':idx,'checked_subsets_by_size':primary,'orbit_representatives':len(rosters[0])}),flush=True)
            if idx in (1,2):
                holes=set(range(1,32))-{x for b in c['binary_lines'] for x in b}
                assert not any(a^b in holes for a in holes for b in holes)
                assert all(not num or (n-8)*(n-12)*(n-16)>=0 for n,num in enumerate(primary,8))
                n1=32*243;n2=n1+32*31*81;n3=n1+3*32*31*81+32*31*30*27
                moment=n3-36*n2+416*n1-1536*729
                assert moment==-5184
                print('Required cubic moment',moment,'contradicts nonnegative contribution for all filtered sizes.',flush=True)
            if idx==0:
                record=work/'class-0.txt';record.write_text(''.join(str(v)+'\n' for v in rosters[0]))
                subprocess.run([sys.executable,str(src/'flat-functional.py'),str(a.catalogue),str(record)],check=True)
if __name__=='__main__':main()
