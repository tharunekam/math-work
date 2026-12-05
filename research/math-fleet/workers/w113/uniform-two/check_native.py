"""Verify the registered Lean source and preserve the native Vega_2 minimum certificate."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    here=Path(__file__).resolve().parent
    request=json.loads((here/'check-request.json').read_bytes());out=Path('uniform-verdict').resolve();out.mkdir(exist_ok=True)
    for name,digest in request['sources'].items():
        if sha(here/name)!=digest:raise ValueError('registered source changed: '+name)
    numeric=here.parent/'transport/anchors/H1N3AnchorNumbers.lean'
    env=os.environ.copy()
    with (out/'enumeration.json').open('wb') as f:
        subprocess.run(['python3','-S',str(here/'emit.py'),str(numeric),str(out/'UniformTwo.lean')],stdout=f,check=True,env=env)
    enumeration=json.loads((out/'enumeration.json').read_bytes())
    assert enumeration==json.loads((here/'enumeration.json').read_bytes())
    assert sha(out/'UniformTwo.lean')==request['sources']['UniformTwo.lean']
    version=subprocess.check_output(['lean','--version'],text=True).strip();assert '4.33.1' in version
    cmd=['lean','-j1','-DautoImplicit=false','-o','UniformTwo.olean','UniformTwo.lean'];start=time.monotonic()
    with (out/'native.log').open('w') as log:r=subprocess.run(cmd,cwd=out,stdout=log,stderr=subprocess.STDOUT)
    source=sha(out/'UniformTwo.lean')
    info={'run':int(os.environ['GITHUB_RUN_ID']),'source_commit':os.environ['GITHUB_SHA'],'source_sha256':source,
          'upstream_anchor_file_sha256':sha(numeric),'lean':version,'command':cmd,'exit':r.returncode,
          'seconds':round(time.monotonic()-start,2),'log_sha256':sha(out/'native.log'),'enumeration':enumeration}
    (out/'receipt.json').write_text(json.dumps(info,indent=2,sort_keys=True)+'\n')
    if r.returncode:raise RuntimeError((out/'native.log').read_text()[-7000:])
    log=(out/'native.log').read_text()
    axs={}
    for short in ('exact_edge_set','exact_evaluation','enumeration_size','all_endpoints_checked','minimum_lower',
                  'sharp','normalized_lower','attained_minimum'):
        name='VegaUniformTwo.'+short
        m=re.search(re.escape(name)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
        assert m,name
        axs[name]=sorted(w.strip() for w in (m[1] or '').split(',') if w.strip())
        assert set(axs[name])<={'propext','Quot.sound','Classical.choice'}
    info.update(axioms=axs,olean_sha256=sha(out/'UniformTwo.olean'),minimum_undirected_normalized='3/169',
                prelude_source_bytes=(out/'UniformTwo.lean').stat().st_size)
    (out/'receipt.json').write_text(json.dumps(info,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':main()
