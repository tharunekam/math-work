"""Stage canonical proof dependencies for the full triple-exclusion theorem.

Usage: python3 prepare_sources.py DESTINATION
The destination must be new. All downloaded files are checked by Git blob ID.
"""
from hashlib import sha1
from pathlib import Path
import re
import sys
from urllib.request import urlopen

output = Path(sys.argv[1])
output.mkdir(parents=True, exist_ok=False)
formal = "google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/"
upstream = "lefttosolve2/open-math-agents/688c48fe95ba7b37479061ef2a411c9549fb66c4/"
work = "tharunekam/math-work/5ac73b6a294a623955f97388b24001959d7b0e46/"
short = "Erdos1052.erdos_1052.R1"
deep = short + ".H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1"
core_modules = [
    "Mathlib.NumberTheory.LucasPrimality", "Mathlib.Algebra.Ring.GeomSum",
    "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Ring",
    "Mathlib.Data.Nat.Factorization.Divisors", "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Mathlib.NumberTheory.Divisors",
]


def fetch(path, blob):
    with urlopen("https://raw.githubusercontent.com/" + path, timeout=90) as response:
        data = response.read()
    actual = sha1(f"blob {len(data)}".encode() + bytes(1) + data).hexdigest()
    if actual != blob:
        raise ValueError(f"Source hash mismatch for {path}: {actual}")
    return data.decode("utf-8")


def span(source, start, stop):
    left = source.index(start)
    return source[left:source.index(stop, left)]


def write(module, source):
    path = output / (module + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding="utf-8")


def in_namespace(name, imports, body):
    return "".join("import " + i + "\n" for i in imports) + "\nnamespace " + name + "\n\n" + body + "\nend " + name + "\n"


f = fetch(formal + "FormalConjectures/ErdosProblems/1052.lean", "8bf54d338ce698892379cac20cec50c8daa6f5c0")
first = fetch(upstream + "reductions/" + short + ".lean", "10c01c7ff558c9e08596993653aaa0a764ad4189")
last = fetch(upstream + "reductions/" + deep + ".lean", "d4d484f850bae90c8f1949b38ccec57ce7ac4281")
primes = fetch(work + "research/math-fleet/workers/w154/valuation53/Repeated53Levels.lean", "95456554e3cf51df74272fadec2e7688e4425dea")
write("ResidualImports", "".join("import " + i + "\n" for i in core_modules))
write("FormalConjectures/ErdosProblems/1052", in_namespace("Erdos1052", ["ResidualImports"],
      span(f, "/-- A proper unitary", "/--\nAre there only")))
short_mod = "R_" + short.replace(".", "_")
deep_mod = "R_" + deep.replace(".", "_")
write("OMAReductions/" + short_mod, in_namespace("OMA." + short_mod, ["FormalConjectures.ErdosProblems.«1052»"],
      span(first, "theorem mem_udiv", "theorem prod_primeFactors_pow_self")
      + span(first, "theorem prod_eq_two_mul", "-- A unitary perfect n has at most")))
parts = [re.search(r"^theorem " + name + r"\b[\s\S]*?(?=\n\n)", last, re.M).group()
         for name in ("mem_pf", "odd_dvd", "single_dvd", "pair_dvd", "fac_one")]
write("OMAReductions/" + deep_mod, in_namespace("OMA." + deep_mod, ["OMAReductions." + short_mod], "\n\n".join(parts)))
write("Repeated53Levels", "import ResidualImports\n\n" + span(primes, "namespace Repeated53Levels", "theorem pow53_dvd") + "end Repeated53Levels\n")
folder = "research/math-fleet/workers/w154/valuation53/"
write("UnitaryOrdinaryPaths", fetch(work + folder + "UnitaryOrdinaryPaths.lean", "855c2f0c7be3cdf31ec796dff1ef3de647ed7880"))
write("Unitary53OddPaths", fetch(work + folder + "Unitary53OddPaths.lean", "4a71bdadf27bfcc00e11ef37cb21642f421c043b"))
modules = ["ResidualImports", "FormalConjectures/ErdosProblems/1052", "OMAReductions/" + short_mod,
           "OMAReductions/" + deep_mod, "Repeated53Levels", "BinaryResidualTripleExclusions",
           "UnitaryOrdinaryPaths", "Unitary53OddPaths", "BinaryLeastPrimeCertificates", "BinaryResidualFiniteBound"]
(output / "order.txt").write_text("\n".join(modules) + "\n", encoding="utf-8")
