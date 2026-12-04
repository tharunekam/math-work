"""Replay the unrestricted square-containing seven-distance computation."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,hashlib,subprocess,sys,gzip,json
D=Path(__file__).resolve().parent

def main():
    with TemporaryDirectory() as t:
        W=Path(t)
        def compare(key,actual):
            saved=(D/key).read_bytes()
            if key.endswith('.gz'):saved=gzip.decompress(saved)
            if saved!=actual.read_bytes():raise ValueError('receipt mismatch '+key)
        def run(src,expected,*args):
            out=W/(expected.removesuffix('.gz'))
            with out.open('wb') as f:subprocess.run([sys.executable,str(D/src),*(str(x) for x in args)],check=True,stdout=f)
            compare(expected,out);return out
        def cpp(src,name):
            exe=W/name
            subprocess.run(['g++','-std=c++20','-O3',str(D/src),'-o',str(exe)],check=True)
            rows=W/(name+'_open.txt');stats=W/(name+'_stats.txt')
            with stats.open('wb') as f:subprocess.run([str(exe),str(rows)],check=True,stdout=f)
            compare(rows.name,rows);compare(stats.name,stats);return rows
        run('majority_orbit.py','majority_orbit.json')
        rows=cpp('three_spectra.cpp','three_spectra')
        ideals=run('three_parameters.py','three_ideals.jsonl.gz',rows)
        ordered=run('ordered_three_palettes.py','three_ordered.json',ideals)
        run('check_palettes.py','three_maximum.json',ordered)
        rows=cpp('two_rotations.cpp','two_rotations')
        ideals=run('two_parameters.py','two_ideals.jsonl.gz',rows)
        one=run('two_finite.py','two_finite.json',ideals)
        curves=run('two_curves.py','two_curves.jsonl.gz',ideals)
        two=run('two_finite.py','two_curve_finite.json',curves)
        if any(b['dim']!='finite' for z in map(json.loads,curves.read_text().splitlines()) for b in z['branches']):raise ValueError('unresolved curve')
        if any(json.loads(p.read_text())['pending'] for p in (one,two)):raise ValueError('unresolved finite branch')
        print('All square-core enumeration stages match the frozen outputs.')
if __name__=='__main__':main()
