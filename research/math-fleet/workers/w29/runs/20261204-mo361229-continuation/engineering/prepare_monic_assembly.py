"""Build the two research packets joining the generic Bertini section to point counts."""
import hashlib
import json
import subprocess
from pathlib import Path

RUN = Path(__file__).resolve().parents[1]
WORKER = RUN.parents[1]
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=RUN, text=True).strip())
SOURCE = RUN / "lean"

# The packets being advanced have historical input, so resolve those inputs by
# immutable Git blob ID even after replacing their probe.lean files.
HISTORICAL = {
    "points": "88faa38e519813dcc67001a8d9fdce5924664dad",
    "curve": "ba3c328018dd0350a3cd67b0191ebea92b1761fe",
    "specialization": "4794a76a56a5056379b9c9e4a21e0034f04ea858",
    "bertini": "b282879bd9949a1d6db85ac6d362943e527b8d71",
    "primitive": "a2514f926d390c793244757d8a8e07771b9b90b8",
}


def archived(name):
    return subprocess.check_output(["git", "cat-file", "blob", HISTORICAL[name]], cwd=ROOT, text=True)


def fragment(name):
    return (SOURCE / (name + ".lean")).read_text()


def packet(lane, parts, names, purpose):
    body = "\n\n".join(parts)
    lines = [line for line in body.splitlines() if not line.startswith(("import ", "#print axioms"))]
    body = "import OMAStatements.S_mo_361229\n" + "\n".join(lines) + "\n"
    theorems = ["ProfiniteDomain." + n for n in names]
    body += "".join("\n#print axioms " + name + "\n" for name in theorems)
    raw = body.encode()
    if len(raw) > 524288:
        raise ValueError(f"{lane} exceeds the research packet size limit")
    target = WORKER / ("verification-" + lane)
    request_file = target / "probe_request.json"
    request = json.loads(request_file.read_text())
    request.update(source_sha256=hashlib.sha256(raw).hexdigest(), purpose=purpose,
                   requested_helper_axiom_reports=theorems, timeout_seconds=1800)
    (target / "probe.lean").write_bytes(raw)
    request_file.write_text(json.dumps(request, indent=2) + "\n")
    print(lane, len(raw), request["source_sha256"])


def main():
    specialized = archived("specialization")
    # The curve packet already defines the common generic line coordinates.
    spreading = specialized.split("namespace ProfiniteDomain.GenericLine", 1)[0]
    packet("hypersurface-relative-threshold",
           [archived("curve"), spreading, fragment("GenericLineSpecialization"),
            fragment("SqrtErrorThreshold"), fragment("HypersurfaceRelativeThreshold"),
            archived("points"), fragment("MonicIncidenceAssembly")],
           ["PointBounds.exists_monic_quotient_point_threshold_of_good_lines",
            "PointBounds.exists_monic_quotient_point_threshold_of_generic_plane"],
           "Deduce uniform normalized quotient point counts from one generic plane section, "
           "including evaluation on the actual Bertini parameter ring.")

    bertini = archived("bertini")
    bertini = bertini[:bertini.index("namespace ProfiniteDomain.FiniteConstants")]
    primitive = archived("primitive")
    primitive = primitive[primitive.index("section MinimalPrimeHelpers"):]
    # The Bertini packet already contains the geometric irreducibility definitions
    # and the domain lemma for tensor products with a rational function field.
    before, after = primitive.split("theorem finite_separableClosure_kernel_aux_domain", 1)
    primitive = before + after[after.index("namespace Polynomial\nopen scoped TensorProduct"):]
    geometric_part = fragment("PrimitiveBertiniIncidence").split("/-- Apply the large-field estimate", 1)[0]
    packet("primitive-generic-plane", [bertini, primitive, geometric_part + "\nend\nend ProfiniteDomain.PointBounds"],
           ["PointBounds.exists_generic_plane_of_primitive_model",
            "PointBounds.exists_primitive_model_with_generic_plane"],
           "Construct the exact generic-section witness of the monic point-count theorem "
           "for a primitive model, then choose such a model for a geometrically irreducible function field.")


if __name__ == "__main__":
    main()
