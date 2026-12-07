"""Dependency order for a W50 research target, with explicit immutable prerequisites."""
from pathlib import Path
import re

DIRECTORIES = ("finite", "incidence", "diameter", "lines", "rings", "certificates/integration")

def order(packet, targets, precompiled=(), directories=DIRECTORIES):
    table = {}
    for folder in directories:
        for path in (packet / folder).glob("*.lean"):
            table.setdefault(path.stem, []).append(path)
    done = set(precompiled)
    stack = set()
    ordered = []
    def visit(name):
        if name in done or name not in table:
            return
        if name in stack:
            raise ValueError(f"cyclic local import {name}")
        options = table[name]
        if len(options) != 1:
            raise ValueError(f"ambiguous local module {name}: {options}")
        path = options[0]
        stack.add(name)
        for dep in re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z][.A-Za-z0-9_]*)\s*$", path.read_text(), re.M):
            visit(dep)
        stack.remove(name)
        done.add(name)
        ordered.append(path)
    for name in targets:
        if name not in table:
            raise ValueError(f"missing source for {name}")
        visit(name)
    return ordered
