"""Compile each local dependency of the geometric prime-progression rate."""
import os
import shutil
import tempfile
from pathlib import Path
import sys

import check_popular_circumcenters as checker
from order_proof_modules import order

if __name__ == "__main__":
    packet = Path(sys.argv[1]).resolve()
    results = Path(sys.argv[2]).resolve()
    project = Path.cwd()
    library = project / ".lake/build/lib/lean"
    required = library / "PrimeNumberTheoremAnd/Consequences.olean"
    if not required.is_file():
        raise FileNotFoundError(required)
    lake_paths = [str(Path(entry).resolve()) for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep) if entry]
    checker.MODULES = [str(path.relative_to(packet).with_suffix("")) for path in order(packet, ["PrimeProgressionGeometry"])]
    with tempfile.TemporaryDirectory(prefix="w50-prime-geometry-") as directory:
        work = Path(directory)
        shutil.copytree(project / "OMAStatements", work / "OMAStatements")
        os.environ["LEAN_PATH"] = os.pathsep.join([str(work), str(library), *lake_paths])
        os.chdir(work)
        try:
            status = checker.main(packet, results)
        finally:
            os.chdir(project)
    sys.exit(status)
