"""Supplementary lexical audit of the pinned 2,189-source Fin10 archive.

This does not execute Lean or claim kernel acceptance. It checks source hashes,
strips nested Lean comments and string/quoted-identifier literals, and counts
reserved proof-escape/declaration tokens and the source import closure.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import tarfile
import zipfile

SOURCE_SHA = "4c17118bc8e22cb80ea27ea374b607a651411707e2fcbf36e4c988cc7378c6af"
PLAN_SHA = "167c4c63b7debd6da3d5cd2f24447f8c1d5f4f0565310eeb73a2c3692b2f1bf3"
TOKENS = ("sorry", "sorryAx", "admit", "axiom", "constant", "native_decide", "unsafe",
          "implemented_by", "extern", "run_tac", "run_elab")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def mask_comments_and_literals(text):
    """Keep newlines/positions while masking nested comments and quoted text."""
    chars = list(text)
    index = 0
    comments = 0
    while index < len(text):
        start = index
        if text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end == -1 else end
            comments += 1
        elif text.startswith("/-", index):
            index += 2
            depth = 1
            while index < len(text) and depth:
                if text.startswith("/-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
            if depth:
                raise ValueError("Unterminated nested Lean comment")
            comments += 1
        elif text[index] == '"':
            index += 1
            while index < len(text):
                if text[index] == "\\":
                    index += 2
                elif text[index] == '"':
                    index += 1
                    break
                else:
                    index += 1
            else:
                raise ValueError("Unterminated string literal")
        elif text[index] == "«":
            end = text.find("»", index + 1)
            if end < 0:
                raise ValueError("Unterminated quoted identifier")
            index = end + 1
        else:
            index += 1
            continue
        for pos in range(start, min(index, len(chars))):
            if chars[pos] not in "\r\n":
                chars[pos] = " "
    return "".join(chars), comments


def partition(plan):
    result = {"shared": plan["shared"],
              "direct_numerical": [m for shard in plan["shards"] for m in shard],
              "historical_numerical": [n.removesuffix(".olean") for n in plan["archived"]
                                       if n.endswith(".olean")],
              "deferred": plan["remaining"], "aggregate": plan["aggregate"]}
    joined = [m for group in result.values() for m in group]
    assert len(joined) == len(set(joined)) == 2189
    assert set(joined) == set(plan["sources"])
    return result


def audit(source_zip, plan_path):
    source_zip, plan_path = Path(source_zip), Path(plan_path)
    assert digest(source_zip.read_bytes()) == SOURCE_SHA
    plan_bytes = plan_path.read_bytes()
    assert digest(plan_bytes) == PLAN_SHA
    plan = json.loads(plan_bytes)
    groups = partition(plan)
    findings, imports, comment_count, source_bytes, seen = [], {}, 0, 0, set()
    token_totals = Counter({token: 0 for token in TOKENS})
    with zipfile.ZipFile(source_zip) as archive:
        assert archive.namelist() == ["ten-source.tar.gz"]
        with archive.open("ten-source.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            for item in tar:
                name = item.name.removeprefix("./")
                if name in ("", ".") and item.isdir():
                    continue
                assert item.isfile() and name not in seen
                seen.add(name)
                data = tar.extractfile(item).read()
                if name == "plan.json":
                    assert data == plan_bytes
                    continue
                assert name.endswith(".lean")
                module = name.removesuffix(".lean")
                assert module in plan["sources"] and digest(data) == plan["sources"][module]
                source_bytes += len(data)
                text = data.decode("utf-8")
                stripped, comments = mask_comments_and_literals(text)
                comment_count += comments
                for match in re.finditer(r"(?<![\w'])" + "(?:" + "|".join(TOKENS) + r")(?![\w'])", stripped):
                    token = match.group(0)
                    token_totals[token] += 1
                    findings.append({"module": module, "token": token,
                                     "line": stripped.count("\n", 0, match.start()) + 1})
                module_imports = []
                for line in re.findall(r"^import[ \t]+([^\r\n]+)", stripped, flags=re.M):
                    names = line.split()
                    assert all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", value) for value in names)
                    module_imports.extend(names)
                imports[module] = module_imports
    assert seen == {m + ".lean" for m in plan["sources"]} | {"plan.json"}
    group_of = {m: group for group, names in groups.items() for m in names}
    census = {}
    for group, names in groups.items():
        deps = Counter(dep for module in names for dep in imports[module])
        census[group] = {"modules": len(names), "import_edges": sum(deps.values()),
                         "unique_dependencies": len(deps),
                         "dependency_partition_edges": dict(sorted(Counter(
                             group_of.get(dep, "external") for module in names for dep in imports[module]
                         ).items())),
                         "external_dependencies": sorted(dep for dep in deps if dep not in group_of)}
    external = sorted({dep for row in imports.values() for dep in row if dep not in group_of})
    direct_policy = all(imports[m] == ["TenCover"] for m in groups["direct_numerical"])
    split_path = plan_path.with_name("historical-source-object-bindings.json")
    split_bindings = json.loads(split_path.read_text())
    historical_policy = len(split_bindings) == 951 and all(
        imports[module] == row["imports"] and plan["sources"][module] == row["source_sha256"]
        for module, row in split_bindings.items())
    known = set(groups["shared"] + groups["direct_numerical"] + groups["historical_numerical"])
    known.update(("Mathlib", "FifteenAssembly"))
    compile_order = {}
    for group in ("deferred", "aggregate"):
        unmet = []
        for module in groups[group]:
            missing = [name for name in imports[module] if name not in known]
            if missing:
                unmet.append({"module": module, "missing_dependencies": missing})
            known.add(module)
        compile_order[group] = {"modules": len(groups[group]), "unmet_dependencies": unmet,
                                "original_order_is_topological": not unmet}
    return {"schema": "e128-fin10-source-only-review-v1",
            "status": "source_hashes_and_lexical_review_complete",
            "source_zip_sha256": SOURCE_SHA, "source_plan_sha256": PLAN_SHA,
            "source_count": len(imports), "source_bytes": source_bytes,
            "masked_comment_blocks": comment_count,
            "token_counts_after_comment_literal_stripping": dict(token_totals),
            "findings": findings, "import_census": census,
            "all_external_imports": external, "all_939_direct_imports_exactly_TenCover": direct_policy,
            "all_951_historical_source_binding_count": len(split_bindings),
            "all_951_historical_ordered_imports_match_bound_source_index": historical_policy,
            "fresh_compile_order_review": compile_order,
            "limitation": "Source-only lexical review. No Lean elaboration, external kernel checker, recursive axiom audit, or proof acceptance is claimed by this report."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source_zip")
    parser.add_argument("--plan", default=str(Path(__file__).with_name("source-plan.json")))
    parser.add_argument("--output", default=str(Path(__file__).with_name("source-only-safety-review.json")))
    args = parser.parse_args()
    report = audit(args.source_zip, args.plan)
    Path(args.output).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: report[k] for k in ["status", "source_count", "source_bytes", "token_counts_after_comment_literal_stripping", "all_external_imports"]}, sort_keys=True))


if __name__ == "__main__":
    main()
