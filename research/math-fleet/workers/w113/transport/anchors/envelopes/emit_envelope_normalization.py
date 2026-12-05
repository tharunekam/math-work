"""Reuse the kernel-accepted finite-sum/vector identities for the original flat graph."""
from pathlib import Path
import sys

src,dst=map(Path,sys.argv[1:])
raw=src.read_bytes()
s=raw.decode()
a=s.index('private theorem sum13');b=s.index('theorem sparse_half_near_anchor')
body=s[a:b].replace('private theorem vector_mass','theorem real_mass').replace('private theorem vector_cost','theorem real_cost')
dst.write_text('import AnchorBridge\n\nnamespace N3Envelope\nopen N3Anchor Finset\nopen scoped BigOperators\n'
               'set_option maxRecDepth 12000\nset_option maxHeartbeats 0\n\n'+body+'end N3Envelope\n')
