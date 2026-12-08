"""Recompute one stage, or a resumable index range, of either ordinary six-chord proof."""
import argparse
import json
import runpy
import subprocess
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent

def read(name):
    return json.loads((BASE / name).read_text())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    parser.add_argument('stage', choices=['factors','pure','mixed','terminal'])
    parser.add_argument('begin', nargs='?', default=0, type=int)
    parser.add_argument('end', nargs='?', default=None, type=int)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    m = manifest['model']
    files = manifest['files']
    span = slice(args.begin, args.end)
    def parts(name):
        return [v for f in files[name] for v in read(f)]
    if args.stage == 'factors':
        F = runpy.run_path(str(BASE/'factor-records.py'))
        G = runpy.run_path(str(BASE/'component-orbits.py'))
        with tempfile.TemporaryDirectory() as work:
            raw = Path(work)/'records.jsonl'
            subprocess.run(['node',str(BASE/'export-records.js'),str(m),str(raw)],check=True)
            table = F['grade'](raw)
        assert table == read(files['factors'])
        pins = [tuple(p[:2]) for p in read('../five-intermediate-chords/cover-6.json')['terminal'][m]['P']]
        assert json.loads(json.dumps(G['orbits'](table['factors'],pins))) == read(files['orbits'])
        print(m, len(table['factors']), 'signed components with full orbit cover')
    elif args.stage == 'pure':
        grade = runpy.run_path(str(BASE/'generic-supports.py'))['dimension_one']
        for source in read(files['generic'])[span]:
            i = source['component']
            assert grade(m,i) == source
            if source['vertical']:
                assert grade(m,i,True) == read(f'generic-{m}/second-{i:04d}.json')
            print(m, i, 'pure')
        if m == 0:
            with tempfile.TemporaryDirectory() as work:
                coords = Path(work)/'vertical.json'
                subprocess.run(['node',str(BASE/'export-generic.js'),'0',str(coords),'--vertical'],check=True)
                assert grade(0,100,True,coords) == read('generic-0/second-0100.json')
    elif args.stage == 'mixed':
        C = runpy.run_path(str(BASE/'component-supports.py'))
        polys, ids = C['T']['polys'](BASE/files['factors'])
        for rec in parts('mixed')[span]:
            i = rec['row']['i']
            assert C['necessary'](i,polys,ids,[10,6][m]) == rec['row']
            print(m, rec['index'], i, 'mixed')
    else:
        grade = runpy.run_path(str(BASE/'terminal-first-batch.py'))['grade']
        qualifiers = {tuple(r['h']):r for r in parts('qualified')}
        for rec in parts('terminal')[span]:
            raw=rec['result']; q=qualifiers[tuple(raw['h'])]
            if raw.get('saturated'):
                with tempfile.TemporaryDirectory() as work:
                    flags=[{'p':z['p'],'u':z['u']} for z in raw['saturated']['grades']]
                    src=Path(work)/'qualifier.json';src.write_text(json.dumps({'qualifier':q,'flags':flags}))
                    s=json.loads(subprocess.check_output(['node',str(BASE/'saturated-first-primes.js'),str(src)]))
                assert s['closed'] and s==raw['saturated']
                out={'model':m,'h':q['h'],'saturated':s,'unresolved':0}
            else:
                out=grade(m,q,signed_guards=raw.get('signedGuards',False))
            assert out == raw
            assert out['unresolved'] == 0
            print(m, rec['i'], raw['h'], 'terminal')

if __name__ == '__main__':
    main()
