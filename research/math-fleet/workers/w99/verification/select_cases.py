"""Select worker checker jobs whose exact source changed in this push."""
import json
import os
import subprocess
from pathlib import Path

parent = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2'
cases = [
    ('exponent-seven','assembly',parent),
    ('next-prime-13','leaf13/candidate',parent+'.R1.H1.R3.H3.R2.H3'),
    ('six-budget-43-other','six43other/candidate',parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H4'),
    ('six-budget-47-after43','six47after43/candidate',parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H1'),
]
before = os.environ.get('BEFORE')
if before and before != '0'*40:
    if subprocess.run(['git','cat-file','-e',before+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--depth=1','origin',before],check=True)
    diff = subprocess.check_output(['git','diff','--name-only',before,os.environ['GITHUB_SHA']],text=True)
    paths = set(diff.splitlines())
else:
    paths = None
selected = [dict(case=case,folder=folder,id=target) for case,folder,target in cases
            if paths is None or f'research/math-fleet/workers/w99/{folder}/{target}.lean' in paths]
# Select the clean one-file commit only when its archived branch changes.
clean_bundle = 'research/math-fleet/workers/w99/leaf13/submission/clean-submission.bundle'
if paths is None or clean_bundle in paths:
    selected.append(dict(case='clean-next-prime-13',folder='leaf13/candidate',
                         id=parent+'.R1.H1.R3.H3.R2.H3',
                         canonical='ae568002c0bd5eb8381202e51f474277ce66d6df'))
with Path(os.environ['GITHUB_OUTPUT']).open('a') as output:
    print('matrix='+json.dumps({'include':selected},separators=(',',':')),file=output)
    print('count='+str(len(selected)),file=output)
