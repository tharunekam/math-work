"""Separate closed resolution checks so the kernel can release pages between runs."""
import argparse
from pathlib import Path
import re


def split(side):
    target = Path(f"Check{side}.lean")
    source = target.read_text()
    header, rest = source.split("theorem checked0 :", 1)
    checks, final = ("theorem checked0 :" + rest).split("theorem no_assignment", 1)
    proofs = re.findall(r"^theorem checked\d+ : [^\n]+$", checks, re.MULTILINE)
    if not proofs or len(proofs) != checks.count("theorem checked"):
        raise ValueError("unexpected check declarations")
    namespace = f"Corner{side}Kernel"
    pages = []
    for index in range(0, len(proofs), 4):
        name = f"CertPage{side}_{index:03d}"
        pages.append(name)
        body = "\n\n".join(proofs[index:index + 4])
        Path(name + ".lean").write_text(header + body + f"\n\nend {namespace}\n")
    imports = "".join("import " + p + "\n" for p in pages)
    target.write_text(imports + header + "theorem no_assignment" + final)
    print(f"{len(proofs)} checks in {len(pages)} modules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("side", type=int, choices=(9, 15))
    split(parser.parse_args().side)
