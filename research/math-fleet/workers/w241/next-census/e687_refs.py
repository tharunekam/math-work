"""Recheck every current fleet and fork head for the exact 687(iii) claim and its registered family."""
from pathlib import Path
import re,sys
from cash_handoff_branches import census
target="Erdos687.erdos_687.parts.iii"
census.CANDIDATES=[target]
census.ANCESTORS={target,"Erdos687.erdos_687"}
census.FAMILY_BYTES=b"Erdos687"
census.FAMILY_PREFIXES=("Erdos687.erdos_687",)
mode,path=sys.argv[1:]
out=Path(path);out.mkdir(exist_ok=True)
{"workers":census.workers,"fork":census.fork}[mode](out)
