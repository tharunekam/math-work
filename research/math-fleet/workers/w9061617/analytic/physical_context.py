"""Measure the opening directives used by the archived original proof text."""
import re


def alias_context(archive, selected_lines):
    used, headers = [], {}
    for module, indices in selected_lines.items():
        source = archive.read(module.replace(".", "/") + ".lean").decode().splitlines()
        for i in sorted(indices):
            used.append(source[i])
        for line in source:
            if re.match(r"^(?:section(?: |$)|namespace |noncomputable section|alias )", line):
                break
            if line.startswith("open ") and " renaming " in line:
                headers[line] = None
    identifiers = set(re.findall(r"[\w'!?]+", "\n".join(used)))
    namespaces = {}
    for line in headers:
        namespace, pairs = line.split(" renaming ", 1)
        names = namespaces.setdefault(namespace, {})
        for pair in pairs.split(","):
            old, name = (part.strip() for part in pair.split("→", 1))
            if name in identifiers:
                if name in names and names[name] != old:
                    raise ValueError("Conflicting mathematical alias " + name)
                names[name] = old
    lines = [
        namespace + " renaming " + ",".join(old + " → " + name for name, old in names.items())
        for namespace, names in namespaces.items() if names
    ]
    text = "\n".join(lines) + "\n"
    return {"bytes": len(text.encode()), "renamings": sum(map(len, namespaces.values())),
            "original_unique_header_lines": len(headers)}
