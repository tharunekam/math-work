"""Assemble the prime-characteristic proof using independently compiled module sources."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

RUN = Path(__file__).resolve().parents[1]
WORKER = RUN.parents[1]
PACKET = WORKER / "verification-generic-line-counting"
SOURCE = RUN / "lean"
BASE = "943c445416652ce6396794d9810ef948ae563bc4"
PREVIOUS = ("W29MonicCount", "W29Bertini", "W29AffineChart")
EXTRA = ("W29AffinePoints", "W29PeriodicPoints", "W29PrimeComponents")


def original_probe(directory):
    root = Path(subprocess.check_output(["git", "-C", RUN, "rev-parse", "--show-toplevel"], text=True).strip())
    path = (WORKER / directory / "probe.lean").relative_to(root)
    return subprocess.check_output(["git", "-C", root, "show", f"{BASE}:{path}"], text=True)


def body(source):
    return "\n".join(line for line in source.splitlines() if not line.startswith(
        ("module", "import ", "public import ", "@[expose] public section", "#print axioms ")))


def source(name):
    return body((SOURCE / (name + ".lean")).read_text())


def namespaces(text, name):
    marker = "namespace " + name
    return re.findall(r"^" + re.escape(marker) + r"$.*?^end " + re.escape(name) + "$", text, re.M | re.S)


def module(name, prior, chunks):
    (PACKET / (name + ".lean")).write_text("import " + prior + "\n\n" + "\n\n".join(chunks) + "\n")


def main():
    # The three affine declarations are the exact source used by the first joined run.
    prior = PACKET / "W29AffinePoints.lean"
    if not prior.exists():
        initial = (PACKET / "probe.lean").read_text()
        if "theorem exists_affine_point_threshold_of_transcendental" not in initial:
            raise ValueError("Original three-declaration affine packet is required")
        module("W29AffinePoints", "W29AffineChart", [body(initial)])
    const = original_probe("verification-constant-field-open")
    # Bertini includes Stacks' absolute-irreducibility prerequisites verbatim. The affine
    # chart already has the fraction-embedding principal-open comparisons.
    const_namespaces = namespaces(const, "ProfiniteDomain.FiniteConstants")
    assert len(const_namespaces) == 3
    cp = body((WORKER / "verification-constant-field-points/probe.lean").read_text())
    module("W29PeriodicPoints", "W29AffinePoints", [
        "open scoped TensorProduct", *const_namespaces[:2],
        *namespaces(const, "ProfiniteDomain.Spreading"), const_namespaces[2], cp,
        source("ZeroDimensionalPointCounts"), source("IntegralPeriodicThreshold"),
        source("GeometricAffineDescent")])
    full = original_probe("verification-prime-endgame")
    # The first blocks constructing finite completions and the affine dimension module
    # were compiled in W29AffineChart. Retain the independent component and reducedness work.
    start = full.index("namespace ProfiniteDomain.Components")
    omit = full.index("namespace ProfiniteDomain.Components\n\n/-- Incomparability")
    tail = full.index("namespace ProfiniteDomain.Reducedness", omit)
    module("W29PrimeComponents", "W29PeriodicPoints", [
        body(full[start:omit]), body(full[tail:]), source("FiniteFieldPoints"),
        source("TwoComponentObstruction"), source("DisjointComponentPoints"),
        source("FiniteExtensions"), source("PrimeComponentObstruction"),
        source("PrimeRegisteredPointTransfer")])
    root = "ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer"
    geometric = "ProfiniteDomain.PointBounds.geometric_affine_point_threshold"
    full_source = ("import OMAStatements.S_mo_361229\nimport W29PrimeComponents\n\n"
                   + source("PrimeCharacteristicDomain") + "\n\n#print axioms " + geometric
                   + "\n#print axioms " + root + "\n")
    names = PREVIOUS + EXTRA
    hashes = {name + ".lean": hashlib.sha256((PACKET / (name + ".lean")).read_bytes()).hexdigest()
              for name in names}
    req = json.loads((PACKET / "probe_request.json").read_text())
    req.update(research_modules=hashes, source_sha256=hashlib.sha256(full_source.encode()).hexdigest(),
               requested_helper_axiom_reports=[geometric, root], timeout_seconds=1800,
               purpose="Prove the prime-characteristic case of the registered question with no extra geometric or analytic hypotheses. Recompile every mathematical dependency.")
    (PACKET / "prime_probe.pending").write_text(full_source)
    (PACKET / "prime_request.pending").write_text(json.dumps(req, indent=2)+"\n")


if __name__ == "__main__":
    main()
