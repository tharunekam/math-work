"""Compare certificate data after expanding Lean's named subtrees and node constructors."""
import hashlib
import re

from review_tree import parse


def parse_tree_declarations(source):
    declarations = {}
    for found in re.finditer(r"^private def (\w+)[^\n]*?: LookupTree :=\n  ([^\n]+)", source, re.M):
        name, expression = found.groups()
        declarations[name] = parse(expression)
    assert "tree" in declarations
    return declarations


def expand_tree(declarations, symbol, keep_parts=False):
    def visit(expr, variables):
        if isinstance(expr, str):
            if expr == ".empty":
                return None
            if keep_parts and re.fullmatch(r"part\d+", expr):
                return expr
            return visit(declarations[expr], {})
        constructor, *args = expr
        if constructor == ".node":
            value, left, right = args
            n = variables[value] if value in variables else int(value)
            return n, visit(left, variables), visit(right, variables)
        assert constructor.startswith("block") and constructor in declarations
        assert len(args) == int(constructor[5:])
        return visit(declarations[constructor], {f"x{i}": int(x) for i, x in enumerate(args)})
    return visit(symbol, {})


def ordered_values(tree):
    if tree is None:
        return []
    value, left, right = tree
    return ordered_values(left) + [value] + ordered_values(right)


def compare_data(new, old):
    a = parse_tree_declarations(new)
    b = parse_tree_declarations(old)
    aa = expand_tree(a, "tree")
    bb = expand_tree(b, "tree")
    assert aa == bb
    aa_top = expand_tree(a, "tree", keep_parts=True)
    bb_top = expand_tree(b, "tree", keep_parts=True)
    assert aa_top == bb_top
    vals = ordered_values(aa)
    assert all(x < y for x, y in zip(vals, vals[1:])) and vals[0] == 0
    digest = hashlib.sha256("".join(f"{n}\n" for n in vals if n).encode()).hexdigest()
    assert digest == '73cf336a306d4372cfe821fcdbe7b478688a6e561d54a53ae4f937da7b0a4be9'
    return a, aa_top, digest
