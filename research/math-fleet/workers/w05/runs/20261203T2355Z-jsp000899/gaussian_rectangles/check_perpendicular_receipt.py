"""Rerun the frozen perpendicular-pair search and compare modulo row ordering."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def canonical(data):
    for row in data:
        row['remaining'].sort(key=lambda item:json.dumps(item,sort_keys=True))
    return json.dumps(data,sort_keys=True,separators=(',',':')).encode()


if __name__=='__main__':
    folder=Path(__file__).parent
    expected=canonical(json.loads((folder/'perpendicular_gcd.json').read_text()))
    actual=canonical(json.loads(subprocess.check_output([sys.executable,str(folder/'perpendicular_gcd.py')])))
    if actual!=expected:
        raise RuntimeError('The independently computed candidate data differ from the saved receipt.')
    print(sha256(actual).hexdigest())
