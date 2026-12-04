"""Replay the bounded last steps in the length-five transport-support corollaries."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import sys

source=Path(__file__).resolve().parents[1]/'search2'/'complete_directions_v3.py'
sys.path.insert(0,str(source.parent))
from complete_directions_v3 import all_ratios, run

parser=ArgumentParser()
parser.add_argument('--exponent', type=int, choices=[160,2000], default=160)
exponent=parser.parse_args().exponent
digits=2*exponent+25
qmax=10**exponent
result=run(5,qmax,all_ratios(5),digits)
assert result['ratios']==7 and not result['solutions']
print(result['counts'])
key={'qmax':qmax} if exponent==160 else {'qmax_decimal_exponent':exponent}
receipt=dict(**key,digits=digits,sha256=sha256(source.read_bytes()).hexdigest(),result=result)
Path(__file__).with_name(f'k5-support-cutoff-q{exponent}.json').write_text(json.dumps(receipt,indent=2)+'\n')
