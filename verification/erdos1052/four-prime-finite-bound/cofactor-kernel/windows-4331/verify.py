"""Replay the cofactor and divisor-residue theorems with the stock Windows release."""
import json
import os
from pathlib import Path
import runpy

RESEARCH = "3aad9a519b0d91ac9f5b685cda8aba014e929059"
PROFILE_REV = "f508e2be79076e8323a43be98ddb75cacf163757"
PROFILE = {
    "BinaryLeastPrimeCertificates": "a81d82b72efd6c2eb8ed1e816969b54fda714653",
    "BinaryResidualMultiplicities": "caeb64f6726327217ec5f12f60b6f9f4e29fe3d1",
    "BinaryResidualCofactorProfile": "5a834ab5b188e0981a59f6f0705e20781dfcded0",
}
CANONICAL = "13db777727d39a402254fca6eb545dcb5d07f4aa"
HELPER = "verification/erdos1052/coprime-cofactors/binary/residual-factors/finite-bound/windows-4331/verify.py"
MATH = {
    "BinaryResidualTripleExclusions": "fae1ee6cc30ab4d73768ed909181ad7922bcb150",
    "BinarySmallResidues": "570dc8cb06f51bbab81e7f199e88c955c8ccbea7",
    "BinaryResidualCofactorGap": "6ec4aefc63c2088a00d8182a49b8265fb500d66e",
    "BinaryDivisorResidues": "3332ef4f03b1ae003f921770b38d4a8cccfbead9",
}
PREFIX = "Erdos1052.erdos_1052."
AURIF = PREFIX + "R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1"
ORDER = PREFIX + "R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3"
SLICES = {AURIF: "19b4569451a9d704fe319109650fa1925cc42fd3",
          ORDER: "3ea9628bb9873735edd53127c4c12ac8061d4bac"}
EXTRA = [
    "Mathlib.Data.Nat.Factorization.Induction", "Mathlib.FieldTheory.Finite.Basic",
    "Mathlib.Tactic.IntervalCases", "Mathlib.Tactic.LinearCombination",
    "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Push",
]
AUDITS = [
    "BinarySmallResidues.small_prime_eq_three", "BinarySmallResidues.cofactor_prime_gt_127",
    "BinaryResidualCofactorGap.residual_binary_gap", "BinaryDivisorResidues.prime_residue",
    "BinaryDivisorResidues.divisor_residue",
]

def module_name(path):
    return "R_" + path.replace(".", "_")

def sliced_source(name, raw):
    namespace = "OMA." + module_name(name)
    start = "namespace " + namespace if name == AURIF else "theorem four_mul_prime_dvd_pred"
    stop = "end EventAurif" if name == AURIF else "/-- For `p > 127`"
    left = raw.index(start)
    right = raw.index(stop, left)
    if name == AURIF:
        right += len(stop)
    body = raw[left:right]
    if name == ORDER:
        body = "namespace " + namespace + "\n" + body
    header = "import ResidualImports\n" + "".join("import " + n + "\n" for n in EXTRA)
    return (header + "\n" + body + "\nend " + namespace + "\n").encode("utf-8")

def main():
    import hashlib
    root = Path.cwd()
    research, canonical, formal = (root / k for k in ["research", "canonical", "formal"])
    template = research/HELPER
    content = template.read_bytes()
    digest = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    if digest != "f45c61776d6aef606ee4fc611aad61bbd41411c3":
        raise ValueError("original Windows replay helper changed")
    api = runpy.run_path(str(template))
    revision, pinned, require = (api[k] for k in ["revision","pinned","require"])
    revision(research, RESEARCH)
    revision(canonical, CANONICAL)
    revision(formal, api["FORMAL"])
    work = Path(os.environ["RUNNER_TEMP"])/"residual-cofactor-replay"
    work.mkdir()
    stage = work/"stage"
    result = root/"result"
    current = api["Receipt"](result/"setup", research=RESEARCH, canonical=CANONICAL, mathlib=api["MATHLIB"])
    try:
        api["prepare"](root/"original",stage,current)
        # The finite replay supplied an import-only prelude. Extend it uniformly to
        # make every tactic used by the later, byte-identical theorem sources available.
        prelude = stage/"ResidualImports.lean"
        original_prelude = prelude.read_bytes()
        original_roots = [line.split()[1] for line in original_prelude.decode().splitlines()]
        roots = list(dict.fromkeys([*original_roots, *EXTRA]))
        expanded_prelude = "".join("import " + name + "\n" for name in roots).encode()
        prelude.write_bytes(expanded_prelude)
        current.data["prelude"] = {"original_sha256": api["sha"](original_prelude),
                                   "staged_sha256": api["sha"](expanded_prelude), "imports": roots}
        for name, expected in MATH.items():
            (stage/(name+".lean")).write_bytes(pinned(research, "lemmas/"+name+".lean", expected))
        inventory = {}
        for name, expected in SLICES.items():
            raw = pinned(canonical, "reductions/"+name+".lean", expected)
            source = sliced_source(name, raw.decode("utf-8"))
            module = "OMAReductions/"+module_name(name)
            (stage/(module+".lean")).write_bytes(source)
            inventory[module] = {"source_path":"reductions/"+name+".lean", "source_blob":expected,
                                 "source_sha256":api["sha"](raw), "staged_sha256":api["sha"](source)}
        current.data["canonical_declaration_spans"] = inventory
        current.data["research_git_blobs"] = MATH
        current.flush()
        loader = root/"native-loader"/api["LOADER"]
        require(api["blob"](loader.read_bytes()) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f", "loader changed")
        release = runpy.run_path(str(loader))
        release["TEMP"].mkdir(exist_ok=True)
        lean = release["toolchain"]()
        os.environ["PATH"] = str(lean.parent)+os.pathsep+os.environ["PATH"]
        version = current.run("lean-version",[lean,"--version"],formal).read_text(encoding="utf-8")
        require(api["LEAN"] in version and "version 4.33.1" in version,version)
        current.run("targeted-mathlib-cache",[lean.with_name("lake.exe"),"exe","cache","get",*roots],formal)
        paths, pins = [], {}
        for pkg in json.loads((formal/"lake-manifest.json").read_bytes())["packages"]:
            dep = formal/".lake/packages"/pkg["name"]
            if pkg["type"] == "git":
                revision(dep,pkg["rev"])
                pins[pkg["name"]] = pkg["rev"]
            paths.append((dep/".lake/build/lib/lean").resolve())
        require(pins["mathlib"]==api["MATHLIB"],"Mathlib checkout mismatch")
        for name in roots:
            require(any((p/(name.replace(".","/")+".olean")).is_file() for p in paths),name)
        current.data.update(lean=version.strip(), release=release["ASSET"], packages=pins)
        current.passed()
        # The first five modules provide the prelude and the published finite replay ancestor declarations.
        order = list(api["ORDER"])[:5] + ["BinaryResidualTripleExclusions", *inventory,
                                          "BinarySmallResidues","BinaryResidualCofactorGap","BinaryDivisorResidues"]
        current = api["Receipt"](result/"cofactor", source_revision=RESEARCH,
                                 canonical_declaration_spans=inventory, research_git_blobs=MATH)
        api["check_stage"](stage,order,[],AUDITS,lean,paths,current,
                           ["BinaryResidualCofactorGap","BinaryDivisorResidues"])
        # Preserve the completed primary receipt. Additional supplier paths, the finite table,
        # multiplicities, and the culminating profile have their own fresh objects and status.
        current = api["Receipt"](result/"profile", source_revision=PROFILE_REV,
                                 ancestors_revision=RESEARCH, research_git_blobs=PROFILE)
        profile_repo = root/"profile"
        revision(profile_repo, PROFILE_REV)
        profile_stage = work/"profile"
        profile_stage.mkdir()
        suppliers = ["UnitaryOrdinaryPaths", "Unitary53OddPaths"]
        for name in suppliers:
            content = (stage/(name+".lean")).read_bytes()
            require(api["sha"](content) == api["ORDER"][name], "changed canonical supplier: "+name)
            (profile_stage/(name+".lean")).write_bytes(content)
        for name, expected in PROFILE.items():
            content = pinned(profile_repo, "lemmas/"+name+".lean", expected)
            (profile_stage/(name+".lean")).write_bytes(content)
        api["check_stage"](profile_stage, [*suppliers,*PROFILE], [stage],
                           ["BinaryLeastPrime53.finite_alternatives_unconditional",
                            "BinaryResidualMultiplicities.exclusions", "BinaryResidualCofactorProfile.cofactor_profile"],
                           lean, paths, current, ["BinaryResidualCofactorProfile"])
    except BaseException as exc:
        if current.data["status"] != "passed":
            current.data.update(status="failed",error=repr(exc),finished_utc=api["utc"]())
            current.flush()
        raise

if __name__ == "__main__":
    main()
