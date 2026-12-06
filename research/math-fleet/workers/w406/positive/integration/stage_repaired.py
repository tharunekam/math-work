"""Stage the disjoint repaired outer proof from its exact 26-module native source receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def rename_lean(text, mapping):
    ordered = sorted(mapping.items(), key=lambda item: -len(item[0]))
    leaves = {old.rsplit(".", 1)[1]: new for old, new in ordered}

    def name(token):
        for old, new in ordered:
            if token == old or token.startswith(old + "."):
                return new + token[len(old):]
        first = token.split(".", 1)[0]
        return leaves[first] + token[len(first):] if first in leaves else token

    output, position, count = [], 0, 0
    while position < len(text):
        start = position
        if text.startswith("--", position):
            end = text.find("\n", position)
            position = len(text) if end < 0 else end
            output.append(text[start:position])
            continue
        if text.startswith("/-", position):
            depth = 1
            position += 2
            while position < len(text) and depth:
                if text.startswith("/-", position):
                    depth += 1
                    position += 2
                elif text.startswith("-/", position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                raise ValueError("Unterminated Lean comment")
            output.append(text[start:position])
            continue
        if text[position] == '"':
            position += 1
            while position < len(text):
                if text[position] == "\\":
                    position += 2
                    continue
                position += 1
                if text[position - 1] == '"':
                    break
            output.append(text[start:position])
            continue
        token = IDENTIFIER.match(text, position)
        if token:
            original = token.group()
            replacement = name(original)
            count += replacement != original
            output.append(replacement)
            position = token.end()
        else:
            output.append(text[position])
            position += 1
    return "".join(output), count


def materialize(evidence, output):
    plan = json.loads((HERE / "isolated-positive-source-plan.json").read_text())
    inventory = []
    for entry in plan["modules"]:
        original = (evidence / entry["input_path"]).read_text()
        if digest(original) != entry["original_sha256"]:
            raise ValueError("Staged source differs from the accepted native source " + entry["original"])
        if entry["shared"]:
            text, renamed = original, 0
        else:
            text, renamed = rename_lean(original, plan["namespace_mapping"])
            committed = (HERE / entry["stored_path"]).read_text()
            if text != committed:
                raise ValueError("The deterministic namespace transform differs from its committed source")
        if digest(text) != entry["sha256"] or renamed != entry["renamed_identifiers"]:
            raise ValueError("Unexpected namespace transform " + entry["module"])
        imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", text, re.MULTILINE)
        if imports != entry["imports"]:
            raise ValueError("The isolated import graph differs from the source plan")
        destination = output / entry["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(text.encode("utf-8"))
        inventory.append({"name": entry["module"], "path": entry["path"],
                          "source_sha256": entry["sha256"], "shared": entry["shared"]})
    wrapper = "MathFleet/W406/Repaired43/Transport.lean"
    target = output / wrapper
    target.parent.mkdir(parents=True, exist_ok=True)
    text = (HERE / "Repaired43Transport.lean").read_text()
    target.write_bytes(text.encode("utf-8"))
    inventory.append({"name": "MathFleet.W406.Repaired43.Transport", "path": wrapper,
                      "source_sha256": digest(text), "shared": False})
    result = {
        "status": "SOURCE_PREPARED_NATIVE_CHECK_PENDING",
        "original_native_run": plan["native_source_run"],
        "sources": inventory,
        "compile_order": [row["path"] for row in inventory],
        "source_only": True,
        "requested_axiom_reports": [
            "MathFleet.W406.Repaired43.ReflectedOuter.finish43",
            "MathFleet.W406.Repaired43.witness_from_original47",
            "MathFleet.W406.Repaired43.registered_from_original47",
        ],
    }
    (output / "isolated-positive-source-manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("staged_green_evidence", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(materialize(args.staged_green_evidence, args.output), indent=2))
