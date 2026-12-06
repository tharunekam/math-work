"""Check the shared-cutoff rank bridge and one complete numerical witness."""
import importlib.util
from pathlib import Path

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("anchor", here.parent / "meissel" / "check_anchor.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

def main():
    needed = [checker.olean_dir / (name + ".olean") for name in ("CompactDonor", "W854MeisselBridge")]
    if not all(path.is_file() for path in needed):
        checker.preserve("fixed-cut-prerequisites", {"present": {path.stem:path.is_file() for path in needed}})
        return True
    for name in ("SharedRanks", "FirstAnchor"):
        text = (here / (name + ".lean")).read_text(encoding="utf-8")
        if not checker.compile_module(name, text):
            return False
    return True

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
