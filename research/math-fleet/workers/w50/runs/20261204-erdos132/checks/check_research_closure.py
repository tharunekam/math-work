"""Check the complete local dependency closure of specified physical theorems."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker
from order_proof_modules import order


if __name__ == "__main__":
    packet, results = map(Path, sys.argv[1:3])
    targets = sys.argv[3:]
    if not targets:
        raise SystemExit("expected at least one target theorem module")
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = [str(source.relative_to(packet).with_suffix("")) for source in order(packet, targets)]
    sys.exit(checker.main(packet, results))
