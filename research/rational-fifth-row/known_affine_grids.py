"""Load the 454 previously checked affine-square classes with their four known rows."""
import json
from fractions import Fraction
from pathlib import Path

from transpose_search import Registry, original


def registry():
    here = Path(__file__).resolve().parent
    def read(name):
        return json.loads((here / name).read_bytes())

    result = Registry()
    original(result, read('seeds.json'))
    for entry in sorted(read('transpose-final.json')['grids'], key=lambda x:x['id']):
        if entry['stage']:
            assert result.add(tuple(entry['compact_roots']), [Fraction(*v) for v in entry['known_rows']],
                              dict(signed_grid=entry['id']), 1) == entry['id']
    for entry in read('transpose-products-combined.json')['additional_grids']:
        assert result.add(tuple(entry['roots']), [Fraction(*v) for v in entry['known']],
                          dict(product_grid=entry['id']), 1) == entry['id']
    assert len(result.grids) == 454
    return result
