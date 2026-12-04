"""Regenerate both q2552 checks using only a C++20 compiler and standard Python."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
assert sys.byteorder == 'little'
out.mkdir(parents=True, exist_ok=False)
for name in ['low', 'high']:
    subprocess.run(['g++', '-std=c++20', '-O3', str(here / (name + '.cpp')), '-o', str(out / name)], check=True)
    subprocess.run([str(out / name)], cwd=out, check=True)
for name, expected in json.loads((here / 'receipt.json').read_text())['sha256'].items():
    result = hashlib.sha256((out / name).read_bytes()).hexdigest()
    assert result == expected, (name, result, expected)
    print(name, result)
