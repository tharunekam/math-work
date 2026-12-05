"""Replay the complete all-multiple height and normalization results for the frozen roster."""
import json,sys
from pathlib import Path
from fractions import Fraction as Q
from all_multiples import run
sys.set_int_max_str_digits(0)
for row in json.loads(Path('result.json').read_text())['rows']:
    print(json.dumps(run(Q(row['t'])),separators=(',',':')),flush=True)
