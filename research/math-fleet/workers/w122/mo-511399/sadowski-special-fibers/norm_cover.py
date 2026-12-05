"""Replay an independent all-height norm proof for a prescribed census row."""
from functools import lru_cache
import json
from pathlib import Path
import subprocess


@lru_cache(maxsize=16)
def verified_norm_cover(index, coefficients):
    if not 0 <= index < 16032:
        raise ValueError(f'Unknown prescribed index {index}')
    if len(coefficients) != 3 or not 0 < coefficients[0] < coefficients[1] < coefficients[2]:
        raise ValueError(f'Malformed coefficients for index {index}')
    root = Path(__file__).resolve().parent
    if index == 11522:
        if coefficients != (699, 1028, 103787):
            raise ValueError('The index-11522 source has changed')
        command = ['node', str(root / 'verify_norm_cover_11522.mjs')]
    else:
        command = ['node', str(root / 'verify_generic_norm_cover.mjs'), *map(str, coefficients)]
    replay = subprocess.run(command, text=True, capture_output=True, check=True, timeout=1800)
    receipt = json.loads(replay.stdout)
    assert tuple(receipt['abc']) == coefficients
    assert receipt['method'] == 'effective-pell-orbits'
    receipt['marks'] = [[int(x), int(y)] for x, y in receipt['marks']]
    return receipt
