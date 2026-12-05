"""Select worker checker jobs whose exact source changed in this push."""
import json
import os
import subprocess
from pathlib import Path

parent = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2'
cases = [
    ('exponent-seven','assembly',parent),
    ('next-prime-13','leaf13/candidate',parent+'.R1.H1.R3.H3.R2.H3'),
    ('six-budget-43-with61','six43with61/candidate',parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H2'),
    ('six-budget-43-with103','six43with103/candidate',parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H3'),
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
# A clean replay is selected when its verified packet is deposited.
clean_cases = [
    ('next-prime-13', 'leaf13', parent+'.R1.H1.R3.H3.R2.H3',
     'ae568002c0bd5eb8381202e51f474277ce66d6df',
     '2f9e858849ab3f24fdbc1339ae13e93cb3ee6407'),
    ('six-budget-47-after43', 'six47after43', parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H1',
     'd78bcb588ac3eb4057842895bf2e347c967c414e',
     '2b29d9fdd8a6530b5a853eb222ef85caa91d238f'),
    ('six-budget-43-with61', 'six43with61', parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H2',
     'ea53d937f249c08153c7a090d0104e71ca00c4a7',
     'cd29f64ef0dc0e6612c9db506b8a4b99084609a0'),
    ('six-budget-43-with103', 'six43with103', parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H3',
     '0757ded1867a94faca17b0bde2c7aff6a32284aa',
     '493b35900b10c5f0218cbeb9aad293e9452861b3'),
    ('six-budget-43-other', 'six43other', parent+'.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H4',
     'ea53d937f249c08153c7a090d0104e71ca00c4a7',
     '5fe4830fc93e969b8ab18a6b381bdb7a1813225d'),
]
for case, area, target, base, head in clean_cases:
    bundle = f'{area}/submission/clean-submission.bundle'
    full_path = f'research/math-fleet/workers/w99/{bundle}'
    if (paths is not None and full_path in paths) or (paths is None and Path(full_path).is_file()):
        selected.append(dict(case='clean-'+case, folder=area+'/candidate', id=target,
                             canonical=base, commit=head, bundle=bundle))
with Path(os.environ['GITHUB_OUTPUT']).open('a') as output:
    print('matrix='+json.dumps({'include':selected},separators=(',',':')),file=output)
    print('count='+str(len(selected)),file=output)
