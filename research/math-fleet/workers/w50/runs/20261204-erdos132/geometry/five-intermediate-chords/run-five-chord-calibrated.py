"""Replay every admissible calibrated seed for chosen five-chord hosts."""
from pathlib import Path
import argparse,json,runpy,time
here=Path(__file__).resolve().parent
runner=runpy.run_path(str(here/'run-calibrated-cramer.py'))
def verify(root,hosts):
    target=root/'calibrated';target.mkdir(parents=True,exist_ok=True)
    for model in hosts:
        path=root/f'inventory-{model}.json'
        while not path.exists():time.sleep(2)
        d=json.loads(path.read_bytes());assert d['labelled']==400
        seeds=[c['seed'] for c in d['classes'] if any(t['valid'] for t in c['branches'])]
        runner['run'](target,model,seeds)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('models',type=int,nargs='+')
    a=p.parse_args();verify(a.root,a.models)
