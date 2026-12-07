"""Turn the exact signed-leaf uses into physical contradictions from the checked stock catalogue."""

from pathlib import Path
import re


def emit(packet, output):
    originals = packet / "certificates/eleven-core/exceptional-lean"
    data = packet / "certificates/eleven-core/stock-physical"
    providers = {6000: "ExceptionalTwoPins", 6001: "ExceptionalTwoPins"}
    for path in sorted(data.glob("ExceptionalCataloguePage*.lean")):
        for case in re.findall(r"^theorem denied(\d+) :", path.read_text(), re.M):
            assert int(case) not in providers
            providers[int(case)] = path.stem
    assert len(providers) == 98
    output.mkdir(parents=True, exist_ok=True)
    case_ids = set()
    retained = 0
    modules = []
    pattern = re.compile(r"exact gram_forbids ctx f actual fit(\d+) raw(\d+) rfl \(by decide\) gram(\d+)")
    for original in sorted(originals.glob("ExceptionalBlocks*.lean")):
        root = original.stem.removeprefix("ExceptionalBlocks")
        source = original.read_text()
        rows = pattern.findall(source)
        retained += source.count("exact main_forbids ")
        assert len(rows) == source.count("exact gram_forbids ")
        assert all(raw == proof for _, raw, proof in rows)
        imports = ["ExceptionalFits" + root, *sorted({providers[int(raw)] for _, raw, _ in rows})]
        lines = [*("import " + name for name in imports),
                 "", "namespace Erdos132.FieldTables.Exceptional.Leaves.Stock",
                 "open Erdos132.FieldTables", "open Erdos132.PlanarGram (Plane)",
                 "open Erdos132.FieldTables.Exceptional.Leaves.Data", ""]
        for fit, raw, _ in rows:
            assert fit not in case_ids
            case_ids.add(fit)
            lines.extend([
                f"theorem rejects{fit} {{A n x R}} (ctx : ElevenCoreContext A n x R)",
                f"    (f : Fin d{fit}.size ↪ Plane) (actual : Actual d{fit} f R) : False := by",
                f"  letI : NeZero s{fit}.k := ⟨by decide⟩",
                f"  exact impossible_blocks ctx f actual fit{fit} denied{raw}",
                f"#print axioms rejects{fit}", ""])
        lines.append("end Erdos132.FieldTables.Exceptional.Leaves.Stock")
        name = "ExceptionalStockBlocks" + root
        (output / (name + ".lean")).write_text("\n".join(lines) + "\n")
        modules.append(name)
    assert (len(case_ids), retained, len(modules)) == (433, 15, 13)
    return modules
