"""Run the fourteen untested native-19 partners after loss of the isolated local executor."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('w102_native33',HERE/'advance-native33-870.py')
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
SCOPE='specimen323-native33-870-rescued-local14'
ROWS=[475,675,676,693,694,705,706,1061,1062,1151,1152,1330,1426,1499]
SOURCE='03aa2ebbd7fcf23227511e635fbab871bdc3826b'

def main():
    request=Path(sys.argv[1]).resolve()
    lane=int(sys.argv[2]);work=Path(sys.argv[3]).resolve()
    assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work'
    assert os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102'
    assert request.parent==HERE/'local-rescue-requests' and lane in (0,1)
    q=base.read(request)
    assert q['scope']==SCOPE and q['rows']==ROWS and q['scientific_source']==SOURCE
    eligible=base.read(HERE/'first-two-conditional-exclusions.json')['eligible_support19_rows']
    assert eligible[6:20]==ROWS and set(ROWS).isdisjoint(eligible[20:])
    for path,blob in q['frozen_blobs'].items():
        assert (base.REPO/path).resolve().is_relative_to(base.REPO)
        assert subprocess.check_output(['git','hash-object','--',path],text=True).strip()==blob
    api=base.imported('w102_publication',base.RUN/'advance.py')
    started=False
    for row in ROWS[lane::2]:
        target=HERE.relative_to(base.REPO)/'results'/'native33-870'/f'native19-{row:04d}.json'
        content=api.remote(target)
        if content is not None:
            saved=json.loads(content)
            assert saved['scope']==SCOPE and saved['native_rows']==[[19,row],[33,870]]
            assert saved['scientific_source']==SOURCE
            continue
        if not started:
            work.mkdir(parents=True,exist_ok=True)
            assert base.prepare(work)==eligible;started=True
        (work/'one.txt').write_text(f'{row} 870\n')
        base.run(work/'pair','one.txt','translated',HERE/'pair-translated-planes.py',base.MEM/'translate-pencil-planes.py',cwd=work)
        output=work/f'translated-{row}-870.txt'
        head=output.read_text().splitlines()[0].split()
        assert [int(k) for k in head[1:3]]==[row,870]
        record={'scope':SCOPE,'scientific_source':SOURCE,'native_rows':[[19,row],[33,870]],'verdict':head[0],
                'waves':int(head[3]),'positive_anchors_processed':int(head[4]),'signed_tests':int(head[5]),'independent_union_count':int(head[6])}
        if head[0]=='translated-open':
            geometry=base.read(output.with_suffix('.geometry.json'))
            assert 'witness' not in geometry and geometry['native_rows']==record['native_rows']
            record['open_fixed_point']=geometry
        else:
            assert head[0] in ('opposite','capacity','translated-conflict')
            report=work/'pulse.json'
            base.run(sys.executable,HERE/'audit-native-translates.py',work,report)
            hits=[x for x in base.read(report)['verified_exclusions'] if x['native_rows']==record['native_rows']]
            assert len(hits)==1 and hits[0]['reason']==head[0]
            record['independent_physical_certificate']=hits[0]
        base.publish(api,target,base.dump(record),row)

if __name__=='__main__':main()
