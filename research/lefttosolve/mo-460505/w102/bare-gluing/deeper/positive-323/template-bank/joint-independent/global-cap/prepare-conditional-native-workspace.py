"""Prepare the 99 signed native second-host cases and reproducible C++ inputs.

Run with the complete global-cap checkout, the directory holding the four
hash-pinned bare input binaries, and an empty or previously prepared work
directory. The initial 215-case partition and twenty (at most eight-row)
conditional intervals are loaded from that checkout by their original ranges.
"""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

def prepare(arc,mat,work):
    work.mkdir(parents=True,exist_ok=True)
    ref=runpy.run_path(str(arc/'replay-four-native-exhaustions.py'))
    for name,checksum in ref['FILE_HASHES'].items():
        if ref['digest'](mat/name)!=checksum:raise ValueError(name)
    retained=json.loads((arc/'native-27-10-signed-215-partition.json').read_bytes())
    allowed={i for i,ids in retained['remaining_with_allowed_support29_rows']}
    case=[]
    for (lo,hi),_ in retained['twenty_range_sources']:
        name=f'native-27-10-deep-19-{lo:03d}-{hi:03d}.json'
        for row in json.loads((arc/name).read_bytes())['records']:
            if row['support19'] in allowed:
                case.append({'i':row['support19'],'model':row['model'],'sha':row['leaf']['physical_sha256']})
    if len(case)!=99 or {r['i'] for r in case}!=allowed:raise ValueError('Incomplete original frontier')
    (work/'root99.json').write_text(json.dumps(case,separators=(',',':'))+'\n')
    shutil.copyfile(arc/'three-conditional-native-domains.json',work/'three-domains.json')
    export=runpy.run_path(str(arc/'export-conditional-rows.py'))
    export['main'](str(arc/'native-short-equivalences-and-1996.json'),
                   str(work/'three-domains.json'),str(arc/'verify-native-equivalences.py'),
                   str(work/'initial-root10-options.txt'))
    for source,target in [('native-pencil-join-stage.cpp','independent-stage-with-joins'),
                          ('native-domain-scoring.cpp','native-domain-scoring')]:
        subprocess.run(['g++','-std=c++20','-O1','-g0',str(arc/source),'-o',str(work/target)],check=True)
    root,=json.loads((work/'three-domains.json').read_bytes())['prefixes'][0]['fixed']
    if [root['support'],root['id']]!=[27,10]:raise ValueError('Bad primary native model')
    table=work/'root.txt'
    table.write_text(' '.join(map(str,[27,10,*(v for cell in root['cells'] for v in cell)]))+'\n')
    keys,flags=mat/'labels.bin',mat/'flags.bin'
    for step in range(1,5):
        prefix=work/f'base-{step}'
        subprocess.run([str(work/'independent-stage-with-joins'),str(mat/'geometry.bin'),
                        str(keys),str(flags),str(table),str(prefix)],check=True)
        keys=Path(str(prefix)+'-keys.bin');flags=Path(str(prefix)+'-flags.bin')
        if ref['digest'](Path(str(prefix)+'-physical.bin'))=='69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e':
            for kind in ('keys','flags','physical'):
                Path(str(prefix)+'-'+kind+'.bin').replace(work/f'rootb-{kind}.bin')
            print(json.dumps({'signed_cases':len(case),'base_stages':step}))
            return
    raise ValueError('Independent starting physical ledger differs from archived root')

if __name__=='__main__':prepare(*(Path(x).resolve() for x in sys.argv[1:]))
