"""Re-execute the two original arithmetic proofs and archive their literal receipts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    out = Path(sys.argv[1])
    out.mkdir()
    request = json.loads((HERE / 'original-global-degree-request.json').read_bytes())
    tasks = [
        (['vega_signed_inverse.py','40'], 'signed-inverse-replay.json'),
        (['verify_degree_threshold.py','complete-vega-37-110.json'], 'complete-vega-37-110-readback.json'),
        (['verify_degree_threshold.py','complete-vega-one-third-index-three.json'], 'complete-vega-one-third-index-three-readback.json'),
        (['verify_all_large_vega_degrees.py','all-index-one-third-block-orders.json'], 'all-index-block-readback.json'),
        (['independent_projective_degree.py'], 'independent-projective-degree-replay.json'),
        (['degree_compact_geometry.py'], 'degree-compact-geometry-replay.json'),
    ]
    for path, expected in request['files'].items():
        assert sha((HERE / path).read_bytes()) == expected, path
    accepted = {}
    for args, filename in tasks:
        raw = subprocess.check_output([sys.executable,*args], cwd=HERE)
        (out / filename).write_bytes(raw)
        assert json.loads(raw) == json.loads((HERE / filename).read_bytes()), filename
        accepted[filename] = sha(raw)
        print('Accepted', filename, accepted[filename], flush=True)
    result = dict(source_commit=request['original_theorem_commit'], workflow_head=os.environ['GITHUB_SHA'],
                  original_inputs=request['files'], accepted=accepted)
    (out / 'verified.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
