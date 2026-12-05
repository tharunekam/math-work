"""Bind each retained-root pair of checked numerical theorems as soon as it becomes available."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import time

from bind_archived_numeric import bind
from check_compiled_sources import compile_files
from emit_projection_aggregate import layout


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path)
    parser.add_argument('--slices',type=int,nargs='+',required=True)
    parser.add_argument('--wait',type=int,default=5400)
    opt=parser.parse_args()
    src=Path(__file__).resolve().parent
    work=opt.work.resolve();support=work/'support'
    generated=work/'root-bind-source';generated.mkdir(exist_ok=True)
    checked=work/'root-bind-objects';checked.mkdir(exist_ok=True)
    pages={r:j for j,(rs,_) in enumerate(layout(src,12)[0]) for r in rs}
    limits={5359:5376,5377:5395,5396:5414,5415:5433,5434:5451,5452:5469}
    todo={(band,r) for band in opt.slices for r in range(band,limits[band]+1)}
    idle=time.monotonic()
    while todo:
        progressed=False
        for band,r in sorted(todo):
            numeric=work/f'band{band}'
            transcript=work/f'band{band}-kernel.log'
            if not transcript.exists():
                continue
            evidence=transcript.read_text()
            if f'Axiom audit passed for ProjectionNumeric{r}.lean' not in evidence:
                continue
            leaf=numeric/f'ProjectionLight{r}.lean'
            data=leaf.read_bytes()
            sha=hashlib.sha256(data).hexdigest()
            if f'{sha} {leaf.name}' not in evidence:
                raise ValueError('numerical evidence omits the slot interface')
            for theorem in ['singles','pairs']:
                if f"ProjectionNumeric.R{r}.{theorem}' depends on axioms:" not in evidence:
                    raise ValueError('numerical proof log does not identify both sealed theorems')
            order=bind(r,data.decode(),pages[r],generated)
            expected={name+'.lean':hashlib.sha256((generated/(name+'.lean')).read_bytes()).hexdigest() for name in order}
            if not (checked/(order[-1]+'.checked.json')).exists():
                compile_files(shutil.which('lean'),generated,[numeric,support],checked,expected,order)
            metadata={'root':r,'band':band,'original_numeric_source_sha256':sha,'source_sha256':expected,
                      'join_page':pages[r],'geometry_pages':[int(n) for n in re.findall(r'import ProjectionPage(\d+)',(generated/(order[0]+'.lean')).read_text())],
                      'statement':f'∀ t, Classified (ambient (codes ({r} : Id)) t)','remaining_premises':0}
            (checked/f'root-{r}.json').write_text(json.dumps(metadata,indent=2)+'\n')
            todo.remove((band,r));progressed=True;idle=time.monotonic()
        if todo and not progressed:
            if time.monotonic()-idle>opt.wait:
                raise SystemExit('numerical sources have ceased arriving')
            time.sleep(5)
    print('all requested retained roots have complete bound kernel proofs; exit status 0',flush=True)


if __name__=='__main__':
    main()
