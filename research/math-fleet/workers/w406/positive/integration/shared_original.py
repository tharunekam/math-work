"""Use the archived ZeroThree declarations directly in the original mathematical soundness proof."""
import re

ARCHIVED = "MathFleet.W114.ZeroThree"
FULL = "MathFleet.W114.OriginalZeroThree"
NAMES = (
    "primList PRIM P100 BOUND128 powMod isCompSlow smallComp w47Gcd w47Residual isComp "
    "eFor eDen isExcluded checkChargeLoop checkChargesRec checkCongRec checkCong checkNode "
    "genChildrenLoop genChildrenRec genChildren greedyA nadd nsub nmul ndiv nmod npow "
    "nbeq_t nbeq_f nble_t nble_f nblt_t nblt_f listProd_eq listSum_eq checkFloor_sound"
).split()
SIMP = "nadd nsub nmul ndiv nmod npow nbeq_t nbeq_f nble_t nble_f nblt_t nblt_f"
BATTERIES_BLOB = "cae8e3d2256195c7441271608174bcb5b76d3c41"


def shared_header():
    return ("open private " + " ".join(NAMES) + " from " + ARCHIVED + "\n\n"
            "attribute [local simp] " + SIMP + "\n\n"
            "abbrev Valid := MathFleet.W114.ZeroThree.Valid\n\n")


def original_soundness(original, pilot):
    imports = "import Batteries.Tactic.OpenPrivate\nimport MathFleet.W114.ZeroThree\n"
    if pilot:
        return (imports + "\n/-! Bind the original archived predicates by their actual kernel identifiers. -/\n"
                "namespace " + FULL + "\n\n" + shared_header()
                + "abbrev nodeTest := checkNode\nabbrev successorList := genChildren\n\n"
                "end " + FULL + "\n")
    start = original.index("private def primList")
    boundary = original.index("private lemma prim_eq")
    prefix, executable, proof = original[:start], original[start:boundary], original[boundary:]
    declarations = re.findall(r"\bprivate (?:def|lemma|theorem|abbrev) ([A-Za-z_0-9]+)", executable)
    used = [n for n in declarations if re.search(r"\b" + n + r"\b", proof)]
    if used != NAMES:
        raise ValueError("The original soundness proof now uses a different set of private declarations")
    prefix = prefix.replace("namespace " + ARCHIVED, "namespace " + FULL)
    proof = proof.replace("end " + ARCHIVED, "end " + FULL)
    return imports + prefix + shared_header() + proof


def append_catalogue(shared, original, with_catalogue):
    prefix = "import MathFleet.W406.CatalogueCore\n"
    marker = prefix + original + "\n"
    if not with_catalogue.startswith(marker):
        raise ValueError("Unexpected native catalogue proof prefix")
    witness = with_catalogue[len(marker):]
    marker = "namespace ClassifierAgreement\n"
    if witness.count(marker) != 1:
        raise ValueError("The original classifier agreement namespace changed")
    private_names = ["powMod", "isCompSlow", "isComp", "w47Residual"]
    witness = witness.replace(marker, marker + "\nopen private " + " ".join(private_names)
                              + " from " + ARCHIVED + "\n")
    for name in private_names:
        witness = re.sub(re.escape(ARCHIVED) + r"\." + name + r"\b", name, witness)
    witness = witness.replace(ARCHIVED + ".compositeTest", FULL + ".compositeTest")
    # The original checkedCanonical opens MathFleet.W114 and names its classifier without the prefix.
    witness = re.sub(r"(?<![A-Za-z0-9_.])ZeroThree\.compositeTest\b", FULL + ".compositeTest", witness)
    return prefix + shared + "\n" + witness
