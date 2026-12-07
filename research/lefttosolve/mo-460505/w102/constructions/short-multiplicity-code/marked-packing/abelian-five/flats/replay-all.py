"""Compare exact labelled mixed-group hyperplane rosters and replay all 21 obstructions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,hashlib,importlib.util,json,subprocess,sys
base=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('scan',base/'scan.py');scan=importlib.util.module_from_spec(s);s.loader.exec_module(scan)
def main():
    p=argparse.ArgumentParser();p.add_argument('catalogues',type=Path);p.add_argument('binary',type=Path);a=p.parse_args()
    files=a.catalogues.resolve();binary=a.binary.resolve()
    anchor=(files/'representative-blocks.json').read_bytes()
    if hashlib.sha256(anchor).hexdigest()!='fd4426299735a78f6dbd070d02ad5f7b5cdc7d371c96d965eba6eea9be0b6853':raise ValueError('wrong 21-class catalogue')
    known={(r['group'],r['id']):{tuple(v) for v in r['blocks']} for r in json.loads(anchor)}
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for name in ['enumerate-group','mixed-independent-halves']:
            subprocess.run(['g++','-std=c++17','-O3',str(base/(name+'.cpp')),'-o',str(work/name)],check=True)
        for group,mods in [('16x2',[16,2]),('8x4',[8,4]),('4x4x2',[4,4,2])]:
            cat=json.loads((files/f'classes-{group}.json').read_bytes())
            for c in cat['classes']:
                k=c['id'];add,blocks,tri=scan.inputs(c,mods)
                assert set(blocks)=={sum(1<<v for v in b) for b in known[group,k]}
                inp=' '.join(str(v) for row in add for v in row)+'\n'+' '.join(map(str,blocks))+'\n'
                first,second=[subprocess.run([work/f],input=inp,check=True,text=True,capture_output=True) for f in ('enumerate-group','mixed-independent-halves')]
                counts=[int(x.split('/')[0]) for x in first.stderr.split()[2:]]
                assert counts==list(map(int,second.stderr.split()))
                a1,a2=[sorted(map(int,r.stdout.split())) for r in (first,second)]
                assert a1==a2 and len(a1)==len(set(a1))
                (work/f'{group}-{k}.txt').write_text(''.join(str(v)+'\n' for v in a1))
                print(group,k,'identical labelled translation representatives',len(a1),flush=True)
        subprocess.run([sys.executable,str(base/'bounded-moment-certificates.py'),str(files),str(work)],check=True)
        subprocess.run([sys.executable,str(base/'flag-certificates.py'),str(files),str(work)],check=True)
        if hashlib.sha256(binary.read_bytes()).hexdigest()!='55f954b1d186fa662f23b1c586e61e0556c7118a43b7db06d8720e1177b187ea':raise ValueError('wrong binary catalogue')
        target=json.loads(binary.read_bytes())['GL_classes'][0]['binary_lines']
        binary_blocks={tuple(sorted(t^v for v in (0,*line))) for t in range(32) for line in target}
        covers=set()
        size=json.loads((base/'size-certificates.json').read_bytes());flags=json.loads((base/'flag-separators.json').read_bytes())
        for x in json.loads((base/'isomorphisms.json').read_bytes()):
            g=x['group'];i=x['id'];key=g+'-'+str(i)
            if size[key] is not None or key in flags and flags[key]['coefficients'] is not None:covers.add((g,i));continue
            transfer=x['equivalent'];assert transfer['target_group']=='binary' and transfer['target_id']==0
            perm=transfer['point_map'];assert sorted(perm)==list(range(32))
            assert {tuple(sorted(perm[v] for v in row)) for row in known[g,i]}==binary_blocks
            covers.add((g,i));print(g,i,'transferred to verified binary class 0',flush=True)
        assert set(known)==covers and len(covers)==21
        print('All 21 mixed-group classes excluded.',flush=True)
if __name__=='__main__':main()
