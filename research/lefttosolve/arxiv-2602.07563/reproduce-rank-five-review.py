"""Replay the independent sharp rank-five audit from the archived directory layout."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    here = Path(__file__).resolve().parent
    data = here / "rank-five"
    review = data / "independent"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "wastlund-rank5"
        checker = root / "wastlund-spectral"
        source.mkdir()
        checker.mkdir()
        for name in ("rank5_coefficients.py", "SHARP_RANK5_RECEIPT.json"):
            shutil.copyfile(data / name, source / name)
        for name in ("review_rank5_sharp.py", "review_rank5_minors.cpp"):
            shutil.copyfile(review / name, checker / name)
        binary = root / "rank5-review"
        subprocess.run(["g++", "-O2", "-std=c++17", str(checker / "review_rank5_minors.cpp"),
                        "-lgmpxx", "-lgmp", "-o", str(binary)], check=True)
        result = subprocess.run(["python", str(checker / "review_rank5_sharp.py"), str(binary), "144"],
                                capture_output=True, text=True, check=True)
        assert json.loads(result.stdout) == json.loads((review / "rank5-sharp-centered.json").read_text())
    print("Reproduced all 39,730 robust endpoint coefficient comparisons.")


if __name__ == "__main__":
    main()
