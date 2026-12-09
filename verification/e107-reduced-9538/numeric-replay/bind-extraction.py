"""Rebind an existing verbatim numerical excerpt to unchanged declarations in a revised source."""
from difflib import SequenceMatcher
from hashlib import sha256
from pathlib import Path
import json
import sys

old_path, manifest_path, new_path, output = map(Path, sys.argv[1:])
old = old_path.read_bytes()
new = new_path.read_bytes()
manifest = json.loads(manifest_path.read_bytes())
digest = lambda data: sha256(data).hexdigest()
assert digest(old) == manifest['source_sha256']
a = old.splitlines(keepends=True)
b = new.splitlines(keepends=True)
matches = SequenceMatcher(a=a, b=b, autojunk=False).get_matching_blocks()

def relocate(first, last, expected):
    for left, right, size in matches:
        if left <= first-1 and last <= left+size:
            start = first+right-left
            end = last+right-left
            assert b[start-1:end] == a[first-1:last]
            assert digest(b''.join(b[start-1:end])) == expected
            return dict(previous_lines=[first,last], revised_lines=[start,end], sha256=expected)
    raise ValueError(f'Changed lines within numerical declaration or finite theorem {first}..{last}')

spans = [relocate(x['first'],x['last'],x['sha256']) for x in manifest['spans']]
proof = relocate(*manifest['proof_lines'],manifest['proof_sha256'])
output.write_text(json.dumps(dict(previous_source_sha256=digest(old),revised_source_sha256=digest(new),
    executable_excerpt_sha256=manifest['executable_excerpt_sha256'],proof_excerpt_sha256=manifest['proof_excerpt_sha256'],
    byte_identical_spans=len(spans),numerical_declarations=spans,finite_kernel_theorem=proof),indent=2)+'\n')
