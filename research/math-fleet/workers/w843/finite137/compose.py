"""Compose the four dependency-sized kernel trees for cutoff 137 with the exact canonical adapter."""
from pathlib import Path
import importlib.util
import sys


def main():
    path = Path(__file__).resolve().parents[1] / "finite-next/export-odd.py"
    spec = importlib.util.spec_from_file_location("odd_certificate", path)
    compiler = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(compiler)
    phase_path = Path(__file__).with_name("check_phase.py")
    spec = importlib.util.spec_from_file_location("checked_phase_source", phase_path)
    phases = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(phases)
    compiler.export(*map(Path, sys.argv[1:]), phase_export=phases.export)


if __name__ == "__main__":
    main()
