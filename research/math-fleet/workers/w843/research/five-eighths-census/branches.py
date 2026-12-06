"""Specialize the original full-tree branch reader to the registered five-eighths target."""
from pathlib import Path
import re
import sys
import census_core as census

target = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
family = "Erdos687.erdos_687.parts.iii"
census.CANDIDATES = [target]
census.ANCESTORS = {family, family+".R3.H1", target}
census.IDS = re.compile(r"Erdos687\.erdos_687(?:\.(?:parts|variants)\.[A-Za-z_][A-Za-z_0-9]*)?(?:\.(?:R|H)\d+)*")
census.FAMILY_BYTES = b"Erdos687"
census.FAMILY_PREFIXES = ("Erdos687.erdos_687",)
out = Path("result")
out.mkdir(exist_ok=True)
{"workers":census.workers, "fork":census.fork}[sys.argv[1]](out)
