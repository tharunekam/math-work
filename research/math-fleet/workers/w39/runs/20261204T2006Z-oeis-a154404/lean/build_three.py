"""Specialize the already used counting and Lucas proof generators to the three-count inputs."""

from pathlib import Path
import json

from build_pratt import build as build_exact
from build_run import build as build_upper


CASES = (
    (166783506456973, "Three", "6c741b4bcfb3744710ace259cfc71c0ff6750398ae121bb6edf89b6609bba0b0",
     "5a32423833698b0fed0b0af393079e178bc094eb3c9a393776878106cdacbefc"),
    (923076444540835, "SecondThree", "cbeea2da48803748dcdf5dd3315cc120e635d0fb344c425e75d4c32b5f2e174b",
     "9017d912d644136b91a2d17d29e64709c836d6da6571b28e92f47bcea29aa3c6"),
    (436077899932483, "ThirdThree", "b661a3c3e1a44941b7fab2230edee58c089db0ab85a1be9a2e4211e7ce2ab186",
     "361e266d3919d38ba2b8c3dbc0be785334d319402632fad538278be66343f5e8"),
)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"cannot replace expected module boundary {old!r}")
    return text.replace(old, new)


def build_case(certificate, witness_file, n, prefix):
    witness = json.loads(witness_file.read_text())
    if witness["n"] != n or json.loads(certificate.read_text())["n"] != n:
        raise ValueError("case mismatch")
    u_namespace = f"HouZengUpperN{n}"
    e_namespace = f"HouZengExactN{n}"
    upper = build_upper(certificate)
    for directive in ("namespace", "end"):
        upper = replace_once(upper, f"{directive} HouZengRegression\n", f"{directive} {u_namespace}\n")
    exact = replace_once(build_exact(witness), "import FourUpper\n", f"import {prefix}Upper\n")
    for directive in ("namespace", "end"):
        exact = replace_once(exact, f"{directive} HouZengFour\n", f"{directive} {e_namespace}\n")
    exact = replace_once(exact, "le_antisymm HouZengRegression.count_le count_ge",
                         f"le_antisymm {u_namespace}.count_le count_ge")
    return {f"{prefix}Upper.lean": upper, f"{prefix}Exact.lean": exact}


if __name__ == "__main__":
    packet = Path(__file__).resolve().parent
    for n, prefix, _, _ in CASES:
        generated = build_case(packet / f"certificate-{n}.json", packet / f"witnesses-{n}.json", n, prefix)
        for filename, text in generated.items():
            (packet / filename).write_text(text)
