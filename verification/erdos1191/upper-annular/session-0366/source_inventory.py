"""Inventory the bounded Lean source syntax used by this frozen finite packet.

Comments (including nested block comments) and string contents are blanked while
preserving line positions. Namespace and section scopes are tracked separately.
Ordinary public abbrev aliases are inventoried exactly like definitions. Private
aliases remain private; unsupported declarations and metaprogramming are rejected.
This is a source-authentication aid, not a substitute for Lean elaboration.
"""

import re


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def code_only(source):
    result = list(source)
    depth = 0
    quoted = False
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                result[i:i + 2] = "  "
                depth += 1
                i += 2
            elif pair == "-/":
                result[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif quoted:
            if source[i] == "\\":
                result[i] = " "
                i += 1
                if i < len(source):
                    if source[i] != "\n":
                        result[i] = " "
                    i += 1
            else:
                if source[i] == '"':
                    quoted = False
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif pair == "/-":
            result[i:i + 2] = "  "
            depth = 1
            i += 2
        elif pair == "--":
            while i < len(source) and source[i] != "\n":
                result[i] = " "
                i += 1
        elif source[i] == '"':
            result[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    require(depth == 0 and not quoted, "unterminated comment/string in inventory")
    return "".join(result)


def inventory(source):
    code = code_only(source)
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", code),
            "placeholder, custom axiom or unsafe declaration")
    require(not re.search(r"(?m)^\s*(?:elab|macro|syntax|run_cmd|opaque|instance|structure|inductive|class)\b", code),
            "unsupported declaration command")
    scopes = []
    declarations, imports, prints = [], [], []
    declaration = re.compile(
        r"(?P<mods>(?:(?:private|protected|noncomputable|public)\s+)*)"
        r"(?P<kind>theorem|lemma|def|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)\b")
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if not stripped:
            continue
        if re.fullmatch(r"(?:public\s+)?import\s+[A-Za-z_][A-Za-z0-9_.]*", stripped):
            imports.append(stripped)
            continue
        match = re.fullmatch(r"namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", stripped)
        if match:
            scopes.append(("namespace", match[1]))
            continue
        normalized = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", stripped)
        match = re.fullmatch(r"(?:(?:noncomputable|public)\s+)?section(?:\s+([A-Za-z_][A-Za-z0-9_]*))?", normalized)
        if match:
            scopes.append(("section", match[1]))
            continue
        match = re.fullmatch(r"end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?", stripped)
        if match:
            require(bool(scopes), "unmatched end at line " + str(lineno))
            kind, label = scopes.pop()
            require(match[1] is None or match[1] == label,
                    "mismatched scope end at line " + str(lineno))
            continue
        if stripped.startswith("#"):
            match = re.fullmatch(r"#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)", stripped)
            require(match is not None, "unsupported source command at line " + str(lineno))
            prints.append({"name": match[1], "line": lineno, "column": len(line) - len(line.lstrip())})
            continue
        match = declaration.match(normalized)
        if match:
            require(match["kind"] in {"def", "theorem", "lemma", "abbrev"}, "unsupported declaration kind")
            if "private" in match["mods"].split():
                continue
            prefix = ".".join(label for kind, label in scopes if kind == "namespace")
            name = match["name"]
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(x for x in (prefix, name) if x)
            declarations.append({"kind": match["kind"], "name": full, "line": lineno})
    require(not any(kind == "namespace" for kind, _ in scopes), "unclosed namespace in inventory")
    names = [row["name"] for row in declarations]
    require(len(names) == len(set(names)), "duplicate public declaration")
    require(all(row["name"] in names for row in prints), "original print is not a public declaration")
    return {"public_declarations": declarations, "imports": imports, "original_prints": prints}
