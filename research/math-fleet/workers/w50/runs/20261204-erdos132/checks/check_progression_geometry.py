"""Compile each local dependency of the geometric prime-progression rate."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker
from order_proof_modules import order

if __name__ == "__main__":
    packet = Path(sys.argv[1]).resolve()
    results = Path(sys.argv[2]).resolve()
    os.environ["LEAN_PATH"] = os.pathsep.join([str(Path.cwd()), os.environ.get("LEAN_PATH", "")])
    checker.MODULES = [str(path.relative_to(packet).with_suffix("")) for path in order(packet, ["PrimeProgressionGeometry"])]
    sys.exit(checker.main(packet, results))
