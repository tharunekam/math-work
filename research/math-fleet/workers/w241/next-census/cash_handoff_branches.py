"""Reuse the full branch census for the live prize-bearing unowned handoffs."""
from pathlib import Path
import re
import sys
import w114_census as census

census.CANDIDATES = ['Erdos126.erdos_126.variants.isLittleO', 'Erdos647.erdos_647', 'Erdos104.erdos_104', 'Erdos661.erdos_661', 'Erdos241.erdos_241', 'Erdos159.erdos_159', 'Erdos161.erdos_161.parts.i', 'Erdos687.erdos_687.parts.iii', 'Erdos99.erdos_99', 'Erdos470.erdos_470.parts.ii', 'Erdos165.erdos_165']
census.ANCESTORS = set(census.CANDIDATES) | {".".join(x.split(".")[:2]) for x in census.CANDIDATES}
census.FAMILY_BYTES = b"Erdos"
census.FAMILY_PREFIXES = tuple(sorted({".".join(x.split(".")[:2]) for x in census.CANDIDATES}))
census.IDS = re.compile(r"Erdos\d+\.erdos_\d+(?:(?:\.(?:R|H)\d+)|(?:\.(?:variants|parts)\.[A-Za-z_][A-Za-z_0-9]*))*")

if __name__ == "__main__":
    mode,directory=sys.argv[1:]
    out=Path(directory);out.mkdir(exist_ok=True)
    {"workers":census.workers,"fork":census.fork}[mode](out)
