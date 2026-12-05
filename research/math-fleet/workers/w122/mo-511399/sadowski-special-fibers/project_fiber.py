"""Run a complete generalized-Pell projection on one Sadowski specialization."""
from pathlib import Path
import json,sys,time
root=Path(__file__).resolve().parent
sys.path[:0]=[str(root.parent/'mixed-pell-quartic'),str(root.parent/'squarepair'),str(root.parent/'primitive-chords')]
import fast_project as fp
import w10_follow as project

def run(t,exponent):
    start=time.monotonic()
    record=next(json.loads(p.read_text()) for p in root.glob('fiber-*-*-*.json') if json.loads(p.read_text()).get('t')==t)
    known=set(record['supplied_marks'])-{0}
    bound=10**exponent
    project.records=fp.fast_records
    result=project.search([1,12*t+7,12*t*t+19*t+8],bound,1000000)
    assert result['status']=='completed'
    hits=dict(result['marks'])
    assert {x for x in known if x<=bound}<=set(hits)
    result.update(t=t,extra=sorted(set(hits)-known),seconds=round(time.monotonic()-start,3))
    (root/f'pell-projection-{t}-{exponent}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(t,exponent,result['norms'],list(hits),result['seconds'],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
