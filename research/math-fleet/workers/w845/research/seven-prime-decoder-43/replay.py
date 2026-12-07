from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent

def build(source, temporary):
    binary = temporary / source
    subprocess.run(["g++", "-O2", "-std=c++17", str(root/(source+".cc")), "-o", str(binary)], check=True)
    return str(binary)

with tempfile.TemporaryDirectory(dir=root.parent) as directory:
    work = Path(directory)
    regenerated = work/"six.tsv"
    checks = [
        [build("catalogue",work),str(regenerated)],
        [build("independent",work)],
        [sys.executable,"-I",str(root/"check-pairs.py"),str(root/"six-collisions.tsv")],
    ]
    report = []
    for command in checks:
        actual = subprocess.check_output(command, text=True).strip()
        print(actual,flush=True)
        report.append(actual)
    if regenerated.read_bytes() != (root/"six-collisions.tsv").read_bytes():
        raise RuntimeError("collision file changed")
    if ("\n".join(report)+"\n").encode() != (root/"receipt.txt").read_bytes():
        raise RuntimeError("receipt changed")
