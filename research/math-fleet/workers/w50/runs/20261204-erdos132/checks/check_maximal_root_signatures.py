"""Independently grade the geometric anchor and maximality arguments."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker

if __name__ == "__main__":
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = ["finite/PlanarGram", "lines/CollinearRare", "finite/MaximalRootSignatures"]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
