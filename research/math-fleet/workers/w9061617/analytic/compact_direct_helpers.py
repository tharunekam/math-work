"""Assemble the two new-lemma fragments of the direct canonical source.

The original canonical phase and its Abel summation lemma precede the first
fragment. The finished positive dyadic estimate and the original critical-line
consequences precede WeakDyadicReuse, which in turn precedes DensityTail.
"""
from pathlib import Path

UNUSED = [
    ("AveragedCorrelation", "theorem average_correlation_step", "/-- A uniform constant survives every square root"),
    ("FiniteACorrelation", "theorem finite_A_of_correlations", "private theorem weighted_row"),
    ("MixedDifferenceMVT", "/-- Uniform bounds transfer from the kth derivative", "#print axioms forwardDiff_mean_value"),
    ("ShiftPowerAverage", "theorem sum_inverse_fourth_root", "#print axioms sum_shift_power"),
    ("IntegerWindowModes", "/-- Only modes 0 and 1 require separate estimates", "#print axioms integer_trapezoid"),
    ("CoarseDerivativeMargins", "theorem derivative_range_overlap", "#print axioms fifth_derivative_error"),
    ("ShiftedDualDerivatives", "theorem shiftedLegendre_iteratedDeriv", "theorem dualWeight_bounds"),
    ("ShiftedDualDerivatives", "theorem shiftedLegendre_dyadic_bounds", "#print axioms shiftedLegendre_dyadic_bounds"),
    ("ShiftedLogDual", "theorem shiftedLegendre_curvature", "#print axioms shiftedLegendre_curvature"),
]

def fragments(files):
    """Return ordered Lean bodies after removing file-only diagnostics."""
    text = {name: data.decode("utf-8") for name, data in files.items()}
    drop_names = ("finite_A_of_correlations", "average_correlation_step", "product_box_mean", "forwardDiff_magnitude", "sum_inverse_fourth_root",
                  "derivative_range_overlap", "seventeen_modes", "shiftedLegendre_dyadic_bounds",
                  "shiftedLegendre_iteratedDeriv", "shiftedLegendre_curvature")
    for name, start, end in UNUSED:
        old = text[name]
        if old.count(start) != 1 or old.count(end) != 1:
            raise ValueError("Ambiguous auxiliary declaration in " + name)
        lo, hi = old.index(start), old.index(end)
        if lo >= hi:
            raise ValueError("Invalid declaration order in " + name)
        text[name] = old[:lo] + old[hi:]
    deps, bodies = {}, {}
    for name, source in text.items():
        lines = source.splitlines(keepends=True)
        imports = []
        while lines and lines[0].startswith("import "):
            module = lines.pop(0)[7:].strip()
            if module in text:
                imports.append(module)
            elif not (module.startswith("Mathlib") or module in ("CanonicalPhases", "CriticalLine")):
                raise ValueError("Unaccounted external source " + module)
        deps[name] = imports
        bodies[name] = "".join(line for line in lines if not line.startswith("#print axioms ")).strip() + "\n"
        for dead in drop_names:
            if dead in bodies[name]:
                raise ValueError("Referenced auxiliary declaration " + dead + " in " + name)
    order = []
    def visit(name, active=()):
        if name in order:
            return
        if name in active:
            raise ValueError("Cyclic local source imports")
        for dep in deps[name]:
            visit(dep, (*active, name))
        order.append(name)
    for name in text:
        if name != "WeakDyadicReuse":
            visit(name)
    if "WeakDyadicReuse" in order:
        raise ValueError("The main estimate depends on its own weak corollary")
    before = "\n".join(bodies[name] for name in order)
    after = bodies["WeakDyadicReuse"]
    return before.encode("utf-8"), after.encode("utf-8"), order


if __name__ == "__main__":
    import argparse
    from measure_direct_inventory import DIRECT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    sources = Path(__file__).resolve().parent
    files = {n: (sources / (n + ".lean")).read_bytes() for n in [*DIRECT, "WeakDyadicReuse"]}
    before, after, _ = fragments(files)
    args.destination.mkdir(parents=True, exist_ok=True)
    (args.destination / "BeforeDyadic.lean").write_bytes(before)
    (args.destination / "AfterDyadic.lean").write_bytes(after)
