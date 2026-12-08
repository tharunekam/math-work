"""Spell the registered parent's private projections explicitly at module boundaries."""
import re

PARENT = "OMAReductions.R_oeis_a325480_R1_H3_R2"
FIELDS = ("factor", "modulus", "deltaInverse", "period", "table")


def projection_calls(section, variable_names):
    receivers = "|".join(variable_names)
    fields = "|".join(FIELDS)
    pattern = rf"\b({receivers})\.({fields})\b"
    return re.sub(pattern, lambda m: f"(PreparedTest.{m[2]} {m[1]})", section)


def bind_registered_fields(source):
    lines = []
    in_open = False
    for line in source.splitlines(keepends=True):
        if line.startswith("open private "):
            in_open = True
        if in_open:
            if " PreparedTest " in line:
                names = " ".join("PreparedTest." + name for name in FIELDS)
                line = line.replace(" PreparedTest ", " PreparedTest " + names + " PreparedTest.mk ")
            line = line.replace("cachedTable period ", "cachedTable A325480Modular.period ")
            if " from " in line or line.lstrip().startswith("from "):
                in_open = False
        lines.append(line)
    source = "".join(lines)
    source = source.replace("| none => period p 47", "| none => A325480Modular.period p 47")
    start = source.index("private theorem calculateRank_as_class")
    end = source.index("def rejectedChoices ", start)
    source = source[:start] + projection_calls(source[start:end], ("test", "t")) + source[end:]
    if "private def fieldsOf " in source:
        start = source.index("private def fieldsOf ")
        end = source.index("private theorem ofFields_fieldsOf ", start)
        section = projection_calls(source[start:end], ("x",))
        section = section.replace("⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩",
                                  "PreparedTest.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2")
        source = source[:start] + section + source[end:]
    return source
