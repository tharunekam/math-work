"""Exercise both source layouts with the original lint executable, never invoking Lean."""
import hashlib
import json
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

import export_mixed_q as exporter

ROOT = Path(__file__).resolve().parent
UPSTREAM = 'cb7862fe472b253346e4746026e73969ef96863a'
BLOBS = {
    'lint.py': '1de1860775096b64aa201a05483e73a5b8309d61',
    'check.sh': '86418813a1ec40ac6f59c89920c7201c5788af1a',
}
EXPECTED_TYPE = 'type_of% @OMA.S_mo_316208.main'

def confirm(ok, reason):
    if not ok:
        raise ValueError(reason)

def main():
    for name, blob in BLOBS.items():
        data = (ROOT/'checker-reference'/name).read_bytes()
        confirm(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob, name)
    with TemporaryDirectory() as temp:
        project = Path(temp)
        for folder in ('data','statements','proofs'):
            (project/folder).mkdir()
        # This minimal one-target catalogue fixture exercises the official extra-target branch.
        # The candidate declaration and stage guard point at the unmodified registered statement.
        (project/'data/catalog.json').write_text('{"problems":[]}\n')
        (project/'data/extra.json').write_text('{"problems":[{"id":"mo-316208"}]}\n')
        copyfile(ROOT/'evidence/S_mo_316208.lean',project/'statements/mo-316208.lean')
        checks = []
        for C in (26,90,91,92,150,220):
            start=C+38
            sources=exporter.canonical_sources(start)
            # Shape-only records. No permutation certificate is supplied to exporter.main here.
            records=[(22+r%8,r//8,[],[0]) for r in range(48)]
            generated=exporter.generated(start,records)
            text=sources+'\n'+generated
            large = C>91
            confirm(('namespace MO316208Prefix258' in sources)==large,'prefix module')
            confirm(('MO316208Prefix258.finite_8_257' in generated)==large,'rest premise')
            confirm(('    omega\n' in generated)==(not large),'empty rest premise')
            confirm('#print' not in text and 'import Lean\n' not in text and 'import Std\n' not in text,'research-only syntax')
            confirm(text.count('OMA.solution')==1,'number of OMA.solution declarations/mentions')
            confirm("import OMAStatements.S_mo_316208\n" == text.splitlines(keepends=True)[0], 'first import')
            confirm(re.search(r'theorem OMA\.solution : type_of% @OMA\.S_mo_316208\.main :=',generated), 'canonical theorem')
            (project/'proofs/mo-316208.lean').write_text(text)
            run=subprocess.run([sys.executable,'-I',str(ROOT/'checker-reference/lint.py'),
                               'proofs/mo-316208.lean','data/catalog.json'],cwd=project,capture_output=True,text=True)
            result=json.loads(run.stdout)
            confirm(run.returncode==0,result.get('errors',run.stderr))
            confirm(result['theorem']=='OMA.solution' and result['target']==EXPECTED_TYPE and result['polarity']=='proof','lint interface')
            checks.append({'C':C,'start':start,'extended_prefix_included':large,'frozen_envelope_bytes':len(sources.encode()),
                           'schema_only_fixture_lint_exit':run.returncode,'expected_type':result['target']})
        result={'official_source_commit':UPSTREAM,'upstream_blob_ids':BLOBS,'registered_statement_blob':exporter.OFFICIAL_BLOB,
                'scope':'Lexical checks of synthetic record shapes, with the actual lint executable and registered statement in a minimal one-target catalogue fixture. No Lean invocation, physical witnesses or positive verdict.',
                'controls':checks,'old_exporter_sha256':exporter.digest((ROOT/'export_mixed_q_v1.py').read_bytes()),
                'exporter_sha256':exporter.digest((ROOT/'export_mixed_q.py').read_bytes()),
                'actual_candidate_present':False,'official_checker_run':False,'full_root_accepted':False}
        print(json.dumps(result,indent=2))
if __name__=='__main__':
    main()
