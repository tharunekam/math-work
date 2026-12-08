"""Try ordinary local arithmetic tactics on the original W843 proof text.

Only replacements confirmed by a successful two-pass native Lean replay are
retained. Namespace layout, theorem statements and high-level arguments remain
in the generated source.
"""
import hashlib
import re

DECL = re.compile(r"^( *)have\s+.*:=\s*by\s*$")
LAST = re.compile(r"(linarith|nlinarith|omega|positivity|ring|norm_num)\b")
KEEP = "W9061617_KEEP_"
CALIBRATION = ("\nexample : True := by\n  first\n  | (trivial <;> done)\n"
               "  | trace \"W9061617_UNEXPECTED_FALLBACK\"\n    trivial\n"
               "example : True := by\n  first\n  | (fail <;> done)\n"
               "  | trace \"W9061617_CALIBRATED_FALLBACK\"\n    trivial\n")


def candidates(source):
    lines = source.splitlines(keepends=True)
    selected = []
    last = 0
    for i, line in enumerate(lines):
        found = DECL.fullmatch(line.rstrip())
        if i < last or not found:
            continue
        level = len(found[1])
        end = i + 1
        while end < len(lines):
            following = lines[end]
            if following.strip() and len(following) - len(following.lstrip(" ")) <= level:
                break
            end += 1
        while end > i + 1 and not lines[end - 1].strip():
            end -= 1
        if end - i < 4:
            continue
        body = "".join(lines[i + 1:end])
        tail = LAST.match(lines[end - 1].strip())
        if not tail or "--" in body or "/-" in body:
            continue
        # Digests identify the unchanged local theorem independently of its file.
        identity = "".join(part[level:] for part in lines[i:end])
        digest = hashlib.sha256(identity.encode()).hexdigest()
        indent = lines[i + 1][:len(lines[i + 1]) - len(lines[i + 1].lstrip(" "))]
        if not indent or len(indent) <= level:
            continue
        selected.append(dict(first=i+1, last=end, tactic=tail[1], sha256=digest,
                             original_bytes=len(body.encode()), indent=indent))
        last = end
    return selected


def render(source, selected, *, verified=None):
    lines = source.splitlines(keepends=True)
    for row in reversed(selected):
        i, end, pad = row["first"], row["last"], row["indent"]
        tactic, key = row["tactic"], row["sha256"]
        if verified is None:
            old = [("  " + line if line.strip() else line) for line in lines[i:end]]
            lines[i:end] = [pad + "first\n", pad + "| (" + tactic + " <;> done)\n",
                            pad + '| trace "' + KEEP + key + '"\n', *old]
        elif key in verified:
            lines[i:end] = [pad + tactic + "\n"]
    return "".join(lines) + (CALIBRATION if verified is None else "")


def approved(native_stdout, selected):
    if "W9061617_CALIBRATED_FALLBACK" not in native_stdout or "W9061617_UNEXPECTED_FALLBACK" in native_stdout:
        raise ValueError("The native diagnostic markers were not calibrated")
    fallback = set(re.findall(KEEP + r"([0-9a-f]{64})", native_stdout))
    keys = {x["sha256"] for x in selected}
    if fallback - keys:
        raise ValueError("Unknown native fallback marker")
    return keys - fallback
