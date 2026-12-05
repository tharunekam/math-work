"""Reproduce the W126 verified geometric projection from the archived ordered RUP proof."""
from pathlib import Path
import json,sys
from hashlib import sha256
from base_offsets import replace
from geometry_words import pack
from clean_bridge import prune

def digest(b):return sha256(b).hexdigest()
src,out=map(Path,sys.argv[1:])
if digest(src.read_bytes())!='c8b0ddab4eef1be880d24873fae02e0a9033e6cc87b366171b5515a9d15220db':
    raise ValueError('unexpected immutable W93 input')
text,g=replace(prune(src.read_text()));data=pack(text).encode()
if digest(data)!='355b8f254fc89e0a484efab81469e693b77cfd228a208b34101b0009e409266a':
    raise ValueError('unexpected final digest')
out.write_bytes(data)
print(json.dumps(dict(input_sha256=digest(src.read_bytes()),source_sha256=digest(data),source_bytes=len(data),packed_frame_width=g),indent=2))
