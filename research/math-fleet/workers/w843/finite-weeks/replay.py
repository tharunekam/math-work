"""Reconstruct and replay the ten printed Weeks witnesses and their exact Lean sources."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
from string import Template


def git_blob(path):
    raw = path.read_bytes()
    return sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def original_inputs(tex, rows):
    for row in rows:
        index = row["prime_index"]
        if index <= 71:
            pattern = rf"\$h\({index}\).*?Start [^\n]+?\\texttt\{{([^}}]+)\}}"
            match = re.search(pattern, tex)
            if match is None:
                raise ValueError(f"missing Table 6 row {index}")
            numeral = int(match[1].replace(r"\allowbreak", "").replace(" ", "")) - 1
        else:
            marker = r"\textbf{$a_{" + str(index) + "}$, certifying"
            section = tex.split(marker, 1)[1].split(r"\begin{quote}\small\ttfamily", 1)[1].split(r"\end{quote}", 1)[0]
            numeral = int("".join(re.findall(r"\d+", section)))
        if str(numeral) != row["first_unit"]:
            raise ValueError(f"original published first unit differs at index {index}")


def instantiate(template, row, period, first, divisors):
    chunks, cases = [], []
    length = row["length"]
    for a in range(0, length, 256):
        count = min(256, length - a)
        end = a + count
        chunks.append(f"private theorem chunk{a} : ∀ i ∈ List.range {count}, Good ({a} + i + 1) := by\n  decide +kernel")
        if end < length:
            cases.append(f"  by_cases h{end} : n ≤ {end}")
            cases.append(f"  · exact fromChunk (a := {a}) (k := {count}) (by omega) h{end} chunk{a}")
        else:
            cases.append(f"  exact fromChunk (a := {a}) (k := {count}) (by omega) hi chunk{a}")
    return template.substitute(reference="Table 6" if row["prime_index"] <= 71 else "Section 8.1",
        cutoff=row["cutoff"], length=length, gap=length+1, first=first, shift=row["shift"],
        period=period, divisors=", ".join(map(str, divisors)),
        chunks="\n\n".join(chunks), cases="\n".join(cases))


def main():
    parser = ArgumentParser()
    parser.add_argument("destination", type=Path)
    parser.add_argument("--tex", type=Path)
    parser.add_argument("--kernel-group", choices=("all","table","section"), default="all")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    prior = root.parent / "finite-published"
    if git_blob(prior / "replay.py") != "e754810316aca5790e7b2d6ce41f4d390de52467":
        raise ValueError("immutable arithmetic verifier changed")
    if git_blob(prior / "PublishedLower.lean") != "78387c8abc20631f6aa54cbaaf53a725fd583400":
        raise ValueError("canonical lower-bound bridge changed")
    spec = spec_from_file_location("published_lower", prior / "replay.py")
    bridge = module_from_spec(spec)
    spec.loader.exec_module(bridge)
    rows = json.loads((root / "witnesses.json").read_bytes())["witnesses"]
    if [row["prime_index"] for row in rows] != [65,66,67,68,69,70,71,100,150,200]:
        raise ValueError("unexpected witness index")
    if args.tex:
        original_inputs(args.tex.read_text(encoding="utf-8"), rows)
    out = args.destination
    out.mkdir(parents=True, exist_ok=True)
    modules = ["PublishedLower"]
    audit = {modules[0]: ["Fleet687.PublishedLower.lower_of_cover"]}
    bridge.write(out / "PublishedLower.lean", (prior / "PublishedLower.lean").read_text(encoding="utf-8"))
    template = Template((root / "Witness.lean.in").read_text(encoding="utf-8"))
    hashes = json.loads((root / "sources.json").read_bytes())
    facts = []
    for row in rows:
        period, first, last, divisors = bridge.build_row(row)
        if str(first) != row["first_unit"]:
            raise ValueError("published endpoint differs after CRT normalization")
        module = "Weeks" + str(row["cutoff"])
        body = instantiate(template, row, period, first, divisors)
        digest = sha256(body.encode()).hexdigest()
        if digest != hashes[module] or body.encode() != (root/"lean"/(module+".lean")).read_bytes():
            raise ValueError("source differs from the independently generated Git source " + module)
        bridge.write(out/(module+".lean"), body)
        modules.append(module)
        audit[module] = ["Fleet687.PublishedLower."+module+"."+t for t in ("cover","lower","period_eq_primorial","consecutive_units")]
        facts.append({"index":row["prime_index"], "cutoff":row["cutoff"], "covered":row["length"],
                      "period":str(period), "first_unit":str(first), "last_unit":str(last), "source_sha256":digest})
    if sum(x["covered"] for x in facts) != 19296 or len(facts) != 10:
        raise ValueError("unexpected verified coverage")
    if args.kernel_group != "all":
        selected = {"Weeks"+str(row["cutoff"]) for row in rows
                    if (row["prime_index"] <= 71) == (args.kernel_group == "table")}
        modules = [name for name in modules if name == "PublishedLower" or name in selected]
        audit = {name:audit[name] for name in modules}
    bridge.write(out / "modules.txt", "\n".join(modules)+"\n")
    bridge.write(out / "audit.json", json.dumps(audit, indent=2)+"\n")
    bridge.write(out / "integer-replay.json", json.dumps(facts, indent=2)+"\n")


if __name__ == "__main__":
    main()
