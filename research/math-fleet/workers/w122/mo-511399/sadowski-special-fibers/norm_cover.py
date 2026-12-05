"""Replay the independent all-height square-class proof for the fixed prescribed row."""
from functools import lru_cache
import json
from pathlib import Path
import subprocess


@lru_cache(maxsize=1)
def verified_norm_cover(index, coefficients):
    if (index, coefficients) != (11522, (699, 1028, 103787)):
        raise ValueError(f'No registered norm proof for index {index}')
    path = Path(__file__).with_name('verify_norm_cover_11522.mjs')
    replay = subprocess.run(['node', str(path)], text=True, capture_output=True, check=True, timeout=1800)
    receipt = json.loads(replay.stdout)
    assert tuple(receipt['abc']) == coefficients
    assert receipt['method'] == 'effective-pell-orbits'
    return receipt
