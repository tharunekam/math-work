"""Audit the submitted Lean tree expression without consulting its generator."""
import hashlib
import json
import re
import sys
from pathlib import Path

from check_orbit import lean_successors, verify


def parse(expression):
    tokens = re.findall(r"[()]|[^()\s]+", expression)
    stack = [[]]
    for token in tokens:
        if token == "(":
            stack.append([])
        elif token == ")":
            args = stack.pop()
            assert args
            stack[-1].append(args)
        else:
            stack[-1].append(token)
    assert len(stack) == 1 and len(stack[0]) == 1
    return stack[0][0]


def main(path):
    raw = path.read_bytes()
    source = raw.decode()
    parts = {}
    blocks = {}
    tree = None
    for decl in re.finditer(r"^private def (block\d+|part\d+|tree) [^\n]*? :=\n  ([^\n]+)", source, re.M):
        name, expression = decl.groups()
        syntax = parse(expression)
        if name.startswith("block"):
            blocks[name] = syntax
        elif name.startswith("part"):
            parts[name] = syntax
        else:
            tree = syntax
    assert tree is not None
    assert set(blocks) == {f"block{i}" for i in range(1, 16)}
    assert set(parts) == {f"part{i}" for i in range(256)}
    visited_parts = []
    def inorder(syntax, variables):
        if isinstance(syntax, str):
            if syntax == ".empty":
                return []
            assert syntax in parts
            visited_parts.append(syntax)
            return inorder(parts[syntax], {})
        operator, *args = syntax
        if operator == ".node":
            assert len(args) == 3
            value, left, right = args
            value = variables[value] if value in variables else int(value)
            return inorder(left, variables) + [value] + inorder(right, variables)
        assert operator in blocks
        assert len(args) == int(operator.removeprefix("block"))
        bindings = {f"x{i}": int(arg) for i, arg in enumerate(args)}
        return inorder(blocks[operator], bindings)

    values = inorder(tree, {})
    assert sorted(parts) == sorted(visited_parts)
    assert all(a < b for a, b in zip(values, values[1:]))
    table = set(values)
    assert values[0] == 0 and 2 in table
    assert all(y in table for x in table for y in lean_successors(6, x))
    from_tree = hashlib.sha256("".join(f"{n}\n" for n in values if n).encode()).hexdigest()
    expected = verify(6)
    assert from_tree == expected["canonical_states_sha256"]
    assert len(values) == 1 + expected["nonzero_states"]
    assert values[-1] == int(expected["greatest"])
    assert source.count("import ") == 1
    assert source.startswith("import OMAReductions.R_oeis_a113917_R1_H2_R1\n")
    upstream = Path(__file__).resolve().parents[2] / "a242802/resume-1314/scout-followup/113917-verifier.lean"
    def generic(text, end):
        return text.split("private def successors", 1)[1].split(end, 1)[0].strip()
    assert generic(source, "private theorem LookupTree.node_all") == generic(upstream.read_text(), "private def tree3")
    assert "private def passes (x : ℕ) : Bool := (successors 6 x).all tree.contains" in source
    assert "theorem OMA.solution : OMA.R_oeis_a113917_R1_H2_R1.H1 := by" in source
    checks = re.findall(r"^private theorem checked(\d+) : part(\d+).all passes = true := by decide \+kernel$", source, re.M)
    assert sorted((int(a), int(b)) for a, b in checks) == [(i, i) for i in range(256)]
    proof = source.split("private theorem all_checked : tree.all passes = true :=", 1)[1].split("theorem closed", 1)[0]
    assert re.findall(r"checked(\d+)", proof) == [str(i) for i in range(256)]
    assert proof.count("LookupTree.node_all (by decide +kernel)") == 255
    def glue_matches(node, applied):
        if isinstance(node, str):
            return applied == "checked" + node.removeprefix("part")
        return (len(applied) == 4 and applied[:2] == ["LookupTree.node_all", "KERNEL"] and
                glue_matches(node[2], applied[2]) and glue_matches(node[3], applied[3]))
    assert glue_matches(tree, parse(proof.replace("(by decide +kernel)", "KERNEL")))
    # Restrict the command surface to exactly the visible definitions, proofs,
    # and local numeric resource options. Ignore the one top-level doc comment.
    uncommented = re.sub(r"/-![\s\S]*?-/", "", source)
    declarations = [line for line in uncommented.splitlines() if line and not line[0].isspace()]
    allowed = ("import OMAReductions.R_oeis_a113917_R1_H2_R1", "namespace A113917BaseSix",
               "open OMA.S_oeis_a113917", "private def ", "private theorem ", "private inductive LookupTree",
               "set_option maxHeartbeats ", "set_option maxRecDepth ", "theorem closed :", "end A113917BaseSix",
               "theorem OMA.solution :", "let ", "  ")
    assert all(line.startswith(allowed) for line in declarations)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|macro|syntax|elab|initialize|run_cmd|partial|opaque)\b", uncommented)
    assert source.rstrip().endswith("theorem OMA.solution : OMA.R_oeis_a113917_R1_H2_R1.H1 := by\n  exact A113917BaseSix.closed")
    assert ("theorem closed : OMA.R_oeis_a113917_R1_H2_R1.H1 := by\n"
            "  exact orbit_bounded (tree := tree) (by decide +kernel) all_checked") in source
    return {"source": path.name, "source_bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "nodes": len(values), "positive": len(values) - 1, "highest_node": str(values[-1]),
            "positive_states_sha256": from_tree, "subtrees": len(parts), "top_partition_nodes": 255,
            "source_text_closure_theorem_matches_upstream": True, "static_closed_tree_check": True,
            "gluing_shape_and_exact_entrypoint_checked": True, "source_directive_screen_passed": True,
            "kernel_acceptance": "Independent inspection of source and concrete tree only. Official checker is separate."}


if __name__ == "__main__":
    print(json.dumps(main(Path(sys.argv[1])), indent=2))
