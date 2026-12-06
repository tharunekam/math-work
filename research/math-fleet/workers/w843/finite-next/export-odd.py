"""Compile a half-length weighted obstruction for the odd prime problem and transfer it to canonical Y."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WORKER = HERE.parent


def half_residue(r, p):
    if p % 2 != 1:
        raise ValueError("modulus is even")
    return ((r + 1) * ((p + 1) // 2)) % p


def fixed(label):
    return [(3, half_residue(int(label[0]), 3)), (5, half_residue(int(label[1]), 5))]


def affine_terms(sign, shift):
    if sign == -1:
        if shift < 0:
            raise ValueError("reflection leaves the natural interval")
        return f"(fun n => {shift} - n)", f"(fun p r => {shift} + p - r)"
    if sign != 1:
        raise ValueError("unexpected multiplier")
    if shift < 0:
        return f"(fun n => n - {-shift})", f"(fun _p r => r + {-shift})"
    return f"(fun n => n + {shift})", f"(fun p r => r + p - {shift} % p)"


def export(baseline, directory, out, contract_file, phase_export=None):
    out.mkdir(parents=True)
    compact = directory / "compact"
    plan = json.loads((directory / "alignment.json").read_bytes())
    manifest = json.loads((compact / "aligned-manifest.json").read_bytes())
    cutoff, width = plan["cutoff"], plan["length"]
    witness = json.loads((directory / f"witness{cutoff}.json").read_bytes())
    if width % 2 or witness["length"] + 1 != width or witness["primes"][0] != 2:
        raise ValueError("not the positive even upper endpoint of the supplied witness")
    primes, size = witness["primes"][1:], width // 2
    half_ns, exact_ns = f"Fleet687.Half{cutoff}", f"Fleet687.Exact{cutoff}"
    loader = importlib.util.spec_from_file_location("weighted", WORKER / "exact61/export_lean.py")
    core = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(core)
    core.NAMESPACE, core.LENGTH, core.PRIMES = half_ns, size, tuple(primes)
    for name in ["WeightedCover", f"Spec{cutoff}", f"Witness{cutoff}"]:
        shutil.copyfile(baseline / f"{name}.lean", out / f"{name}.lean")
    shutil.copyfile(HERE / "Transport.lean", out / "Transport.lean")
    for name in ["QuadraticResidual", "ParityQuotient"]:
        shutil.copyfile(WORKER / f"quadratic/{name}.lean", out / f"{name}.lean")

    spec_name = f"HalfSpec{cutoff}"
    spec = (baseline / f"Spec{cutoff}.lean").read_text()
    old_primes = f"def primes : List Nat := {witness['primes']}"
    old_width = f"⟨primes, {width},"
    if spec.count(old_primes) != 1 or spec.count(old_width) != 1:
        raise ValueError("baseline specification changed")
    spec = spec.replace(exact_ns, half_ns).replace(old_primes, f"def primes : List Nat := {primes}")
    (out / f"{spec_name}.lean").write_text(spec.replace(old_width, f"⟨primes, {size},"))
    leaves, joins, maps, map_names = [], [], [], []
    all_labels = {tuple(fixed(f"{b}{c}")) for b in range(3) for c in range(5)}
    finished = set()
    phase_modules, phase_roots, phase_audits = [], [], {}
    verified_leaf_count = 0

    def emit(node, profile):
        if "prime" in node:
            p = node["prime"]
            if p not in primes or any(p == q for q, _ in profile) or len(node["children"]) != p:
                raise ValueError("invalid odd residue split")
            for r in range(p):
                old_r = (2 * r - 1) % p
                if half_residue(old_r, p) != r:
                    raise ValueError("residue map is not invertible")
                emit(node["children"][old_r], profile + [(p,r)])
            joins.append(core.branch(profile, p))
        else:
            if any(n % 2 != 1 for n, _ in node["sites"]):
                raise ValueError("the original weighted site has even parity")
            sites = sorted(((n + 1) // 2, w) for n, w in node["sites"])
            leaves.append(core.leaf(profile, sites))

    for entry in manifest["representatives"]:
        label = entry["label"]
        raw = (compact / "profiles" / (label + ".json")).read_bytes()
        if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("profile digest changed")
        row = json.loads(raw)
        if row["profile"] != [0, int(label[0]), int(label[1])]:
            raise ValueError("incorrect normalized profile")
        if phase_export is None:
            before = len(leaves)
            emit(row["tree"], fixed(label))
            checked_leaves = len(leaves) - before
        else:
            with TemporaryDirectory() as temporary:
                phase_dir = Path(temporary) / "phase"
                receipt, audits = phase_export(label, phase_dir)
                root = receipt["root_module"]
                modules = (phase_dir / "modules.txt").read_text().splitlines()
                expected = half_ns + "." + core.name(fixed(label))
                if (receipt["source_sha256"] != entry["sha256"]
                        or receipt["declaration"] != expected or audits.get(root) != [expected]
                        or modules[:2] != ["WeightedCover", spec_name] or modules[-1] != root
                        or len(set(modules)) != len(modules) or len(modules) != receipt["modules"]):
                    raise ValueError("phase exporter returned a different root or dependency list")
                for module in modules:
                    if not module.isidentifier():
                        raise ValueError("invalid phase module name")
                    source = phase_dir / (module + ".lean")
                    destination = out / source.name
                    if destination.exists():
                        if module not in {"WeightedCover", spec_name} or source.read_bytes() != destination.read_bytes():
                            raise ValueError("different source for a shared declaration")
                    else:
                        shutil.copyfile(source, destination)
                phase_modules.extend(modules[2:])
                phase_roots.append(root)
                phase_audits[root] = [expected]
                checked_leaves = receipt["leaves"]
        if checked_leaves != entry["leaves"]:
            raise ValueError("leaf count differs")
        verified_leaf_count += checked_leaves
        if tuple(fixed(label)) in finished:
            raise ValueError("duplicate source phase")
        finished.add(tuple(fixed(label)))
    for action in plan["translations"]:
        origin, destination = fixed(action["source"]), fixed(action["target"])
        if tuple(origin) not in finished or tuple(destination) in finished:
            raise ValueError("invalid source or repeated transported phase")
        sign = action["sign"]
        numerator = action["shift"] + 1 - sign
        if numerator % 2:
            raise ValueError("the affine map does not preserve the odd sites")
        move, back = affine_terms(sign, numerator // 2)
        name = f"transfer_{action['source']}_{action['target']}"
        maps.append(f"theorem {name} : Fleet687.Weighted.TransportOK spec "
                    f"{core.literal(reversed(origin))} {core.literal(reversed(destination))}\n"
                    f"    {move} {back} = true := by decide +kernel\n\n#print axioms {name}")
        map_names.append(half_ns + "." + name)
        joins.append(f"theorem {core.name(destination)} : BlockedFromPrimes "
                     f"{core.literal(reversed(destination))} :=\n"
                     f"  Fleet687.Weighted.blocked_of_transport {name} {core.name(origin)}")
        finished.add(tuple(destination))
    if finished != all_labels or verified_leaf_count != manifest["explicit_leaves"]:
        raise ValueError("the certificate omits a normalized phase")
    for r in range(3):
        joins.append(core.branch([(3,r)],5))
    joins.append(core.branch([],3))
    joins.append("theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a := by\n"
                 "  intro exists_cover\n  obtain ⟨a, covered⟩ := exists_cover\n  exact blocked_ a (by intro z member; cases member) covered")
    joins.append("#print axioms no_cover_from_primes")

    transport, cases = f"HalfTransport{cutoff}", f"HalfCases{cutoff}"
    core.module(out, transport, [spec_name, "Transport"], maps)
    leaf_modules = []
    batch = 12
    for i in range(0, len(leaves), batch):
        name = f"HalfLeaves{cutoff}_{i // batch:03}"
        core.module(out, name, [spec_name], leaves[i:i + batch])
        leaf_modules.append(name)
    core.module(out, cases, [spec_name, transport, "Init.Data.Fin.Lemmas", *leaf_modules, *phase_roots], joins)

    exact = f"Exact{cutoff}"
    adapter = (baseline / f"{exact}.lean").read_text()
    adapter = adapter.replace(f"import Cases{cutoff}\n", f"import {cases}\nimport ParityQuotient\n")
    first = adapter.index("theorem not_cover_upper ")
    end = adapter.index("theorem cover_iff ", first)
    upper = f"""theorem not_cover_upper : ¬ Green46.IsCoveredByResidues {cutoff} {width} := by
  have complete : ∀ p : Fin {cutoff + 1}, p.val.Prime → p.val ≠ 2 → p.val ∈ {half_ns}.primes :=
    by decide +kernel
  intro covered
  obtain ⟨a, odd⟩ := Fleet687.ParityQuotient.halve_even_cover (k := {size}) covered
  apply {half_ns}.no_cover_from_primes
  refine ⟨a, fun m lo hi => ?_⟩
  change m ≤ {size} at hi
  obtain ⟨p, bound, prime, different, hit⟩ := odd m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ prime different, hit⟩

"""
    (out / f"{exact}.lean").write_text(adapter[:first] + upper + adapter[end:])
    modules = ["WeightedCover","Transport",f"Spec{cutoff}",f"Witness{cutoff}","QuadraticResidual",
               "ParityQuotient",spec_name,transport,*phase_modules,*leaf_modules,cases,exact]
    (out / "modules.txt").write_text("\n".join(modules)+"\n")
    contract = {
        "WeightedCover": ["Fleet687.Weighted."+name for name in ("leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues")],
        "Transport": ["Fleet687.Weighted.blocked_of_transport"],
        "QuadraticResidual": ["Fleet687.Quadratic.residual_iff_eventual","Fleet687.Quadratic.residual_of_little_o"],
        "ParityQuotient": ["Fleet687.ParityQuotient."+name for name in ("double_odd_cover","halve_even_cover","cover_iff_odd_half","maximum_eq_twice_add_one")],
        f"Witness{cutoff}": [exact_ns+"."+name for name in ("integer_cover","translated_residues","period_eq_prime_product","consecutive_units")],
        transport: map_names, cases: [half_ns+".no_cover_from_primes"],
        exact: [exact_ns+"."+name for name in ("cover_lower","not_cover_upper","cover_iff","exact_on_interval")],
    }
    contract.update(phase_audits)
    contract_file.write_text(json.dumps(contract,indent=2)+"\n")


if __name__ == "__main__":
    export(*map(Path, sys.argv[1:]))
