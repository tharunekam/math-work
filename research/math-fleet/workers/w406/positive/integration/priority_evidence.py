"""Check the native root-4922 evidence from the priority Windows run."""
import re

SOURCE = "19509bbaac0d2413af396f80bb5349f8454e6694"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
THEOREM = "MathFleet.W406.Certified.Boundary4922"
EXPECTED = {
    "MathFleet/W114/ZeroThree.lean":
        "59d41ff9bf19b873f8a0998ab4606da8292f94d90d104f2082ebb777a0e5887a",
    "MathFleet/W406/Certified/Boundary4922Block0000.lean":
        "a9780488ea2671c17b900c9c7b1fbf40b79d85321fcd739c6c7320e3fdb6d573",
    "MathFleet/W406/Certified/Boundary4922.lean":
        "1c794a91effdf92f757ee6638ef8da1b7666bf8f15462f6ff1ff83bf4c947fdc",
}
PROFILE = {"index": 4922, "nodes": 677, "terminal": 143, "modules": 7,
           "root": "Boundary4922", "blocks": 1}


def check_root(receipt):
    """Use the three successful compiler commands and the root's own axiom report."""
    manifest = receipt["source_manifest"]
    if (receipt["source_commit"] != SOURCE or manifest["source_commit"] != SOURCE or
            "version 4.33.1," not in receipt["lean_version"] or
            COMPILER not in receipt["lean_version"] or manifest["priority_root"] != PROFILE):
        raise ValueError("Unexpected priority root input, compiler or source revision")
    sources = {row["path"]: row["sha256"] for row in manifest["sources"]}
    commands = receipt["commands"][:3]
    if [row["source"] for row in commands] != list(EXPECTED):
        raise ValueError("The native run did not compile the three priority modules in order")
    for row in commands:
        path = row["source"]
        if (sources.get(path) != EXPECTED[path] or row["source_sha256"] != EXPECTED[path] or
                row["exit"] != 0 or row["stderr"] or
                re.search(r"\b(?:error|warning):", row["stdout"]) or
                "-DwarningAsError=true" not in row["command"]):
            raise ValueError("Missing clean native Lean check for " + path)
    stdout = commands[-1]["stdout"]
    name = re.escape("'" + THEOREM + "'")
    if re.search(name + " does not depend on any axioms", stdout):
        axioms = []
    else:
        match = re.search(name + r" depends on axioms:\s*\[([^\]]*)\]", stdout)
        if not match:
            raise ValueError("Missing root-4922 axiom report")
        axioms = sorted(item.strip() for item in match[1].split(","))
    if not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("Unsupported root-4922 axiom")
    return {"root": 4922, "theorem": THEOREM, "exit": 0, "axioms": axioms,
            "run": receipt["run"], "worker_commit": receipt["worker_commit"],
            "source_commit": SOURCE}, dict(EXPECTED)
