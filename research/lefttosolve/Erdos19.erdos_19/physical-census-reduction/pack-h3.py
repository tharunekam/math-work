"""Assemble the checked fleet modules into one upstream-format H3 proof source."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

PARENT = "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1"
ROOT = Path("research/lefttosolve/Erdos19.erdos_19")
PHYSICAL = ROOT / "physical-census-reduction"
KNOWN = {
    "E19PaletteTransport": ROOT / "palette-transport",
    "E19PhysicalPalette": ROOT / "physical-palette-classification",
    "E19PhysicalCensus": PHYSICAL,
    "E19ArbitraryHole": PHYSICAL,
    "E19RegisteredPalette": PHYSICAL,
    "E19RegisteredFresh": PHYSICAL,
    "E19NineParent": PHYSICAL,
    "E19DisjointTriples": PHYSICAL,
    "E19PhysicalMatchingExtension": PHYSICAL,
    "E19FreshMatching": PHYSICAL,
    "E19ExactPaletteTable": PHYSICAL,
    "E19MaskKey": PHYSICAL,
    "E19PalettePigeonhole": ROOT / "support-twelve-census-induction/sources",
}
MODULE = re.compile(r"[A-Z][A-Za-z0-9_]*\Z")
CONSTANT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
CAP = 512 * 1024
REG = "R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT)

def assemble(fleet, worker, cert_dirs, roots):
    manifest, bodies, active = {}, [], set()
    original = worker / "research/math-fleet/workers/w9061618/research"

    def collect(name):
        if name in manifest:
            return
        if not MODULE.fullmatch(name) or name in active:
            raise ValueError(f"invalid or circular module import: {name}")
        if name in KNOWN:
            path = fleet / KNOWN[name] / (name + ".lean")
        else:
            found = [d / (name + ".lean") for d in [original, *cert_dirs]
                     if (d / (name + ".lean")).is_file()]
            if not found:
                raise FileNotFoundError(name)
            hashes = {sha256(p.read_bytes()).digest() for p in found}
            if len(hashes) != 1:
                raise ValueError(f"conflicting sources for {name}: {found}")
            path = found[0]
        active.add(name)
        data = path.read_bytes()
        content = data.decode("utf-8").splitlines()
        body = []
        for line in content:
            stripped = line.strip()
            if stripped.startswith("import "):
                for dep in stripped[7:].split():
                    if dep not in ("Mathlib", "Init") and not dep.startswith(("Mathlib.", "Init.")):
                        collect(dep)
            elif not re.fullmatch(r"#print axioms [A-Za-z0-9_.']+", stripped):
                body.append(line)
        active.remove(name)
        manifest[name] = {"source_file": path.name, "sha256": sha256(data).hexdigest()}
        bodies.append("\n".join(body).strip())
    for root in roots:
        collect(root)
    return "\n\n".join(bodies) + "\n", manifest

def write_result(output, src, manifest):
    data = src.encode("utf-8")
    if len(data) > CAP:
        raise ValueError(f"source is {len(data)} bytes; registered step limit is {CAP}")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        stream.write(data)
    return {"source_bytes": len(data), "source_sha256": sha256(data).hexdigest(),
            "limit_bytes": CAP, "modules": manifest}

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["interface", "proof"])
    parser.add_argument("--fleet", type=Path, required=True)
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--certificate-dir", type=Path, action="append", default=[])
    parser.add_argument("--certificate-module")
    parser.add_argument("--certificate-constant")
    parser.add_argument("--only-six-through-eleven", action="store_true")
    parser.add_argument("--matching-extension", action="store_true")
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    fleet, worker, output = args.fleet.resolve(), args.worker.resolve(), args.output.resolve()
    if args.mode == "interface":
        if args.certificate_module or args.certificate_constant or args.only_six_through_eleven or args.matching_extension:
            parser.error("certificate arguments require proof mode")
        body, manifest = assemble(fleet, worker, [], ["E19RegisteredPalette", "E19PalettePigeonhole"])
        src = "import Mathlib\n\n" + body + "\n#print axioms E19RegisteredPalette.classified_H3\n"
    else:
        if not (args.upstream and args.certificate_module and args.certificate_constant):
            parser.error("proof mode requires an upstream checkout, certificate module and certificate theorem")
        if not CONSTANT.fullmatch(args.certificate_constant) or not MODULE.fullmatch(args.certificate_module):
            parser.error("expected a Lean theorem identifier and a single module name")
        upstream = args.upstream.resolve()
        rel = Path("proofs") / (PARENT + ".H3.lean")
        if output != upstream / rel:
            parser.error(f"write the proof in the clean submission checkout at {rel}")
        roots = ["E19RegisteredFresh" if args.matching_extension else "E19ArbitraryHole"]
        cert = args.certificate_constant
        if args.only_six_through_eleven:
            roots.append("E19PalettePigeonhole")
            lemma = "E19RegisteredFresh.six_through_eleven" if args.matching_extension else "E19PalettePigeonhole.only_six_through_eleven"
            cert = "(" + lemma + " " + cert + ")"
        roots.append(args.certificate_module)
        body, manifest = assemble(fleet, worker, args.certificate_dir, roots)
        if args.matching_extension:
            ending = "  exact E19RegisteredFresh.exact_H3 " + cert + "\n"
        else:
            ending = ("  intro L minimum linear pairs _ many _ _ upper critical support\n"
                      + "  exact E19ArbitraryHole.color_of_classified_geometry L minimum linear pairs "
                      + "upper many support critical " + cert + "\n")
        src = ("import OMAReductions." + REG + "\nimport Mathlib\n\n" + body
               + "\ntheorem OMA.solution : OMA." + REG + ".H3 := by\n"
               + ending)
    result = write_result(output, src, manifest)
    if args.mode == "proof":
        subprocess.run([sys.executable, "-I", "tools/lint.py", rel.as_posix(), "data/catalog.json"],
                       cwd=upstream, check=True)
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
