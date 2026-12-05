"""Case-specific inputs shared by the 16-point signotope generator and validators."""
from dataclasses import dataclass
import json
from pathlib import Path
import re


@dataclass(frozen=True)
class Anchor:
    points: tuple[int, int, int]
    sign: bool
    witness: str

    @property
    def key(self):
        return (*self.points, self.sign)


@dataclass(frozen=True)
class CaseSpec:
    problem: str
    declaration: str
    target: str
    module: str
    namespace: str
    author: str
    branch_description: str
    adapter_lines: tuple[str, ...]
    anchors: tuple[Anchor, ...]

    @classmethod
    def load(cls, path):
        data = json.loads(Path(path).read_text(encoding='utf-8'))
        ident = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*')
        for field in ('problem', 'declaration', 'target', 'module', 'namespace'):
            if not isinstance(data[field], str) or not ident.fullmatch(data[field]):
                raise ValueError(f'Invalid dotted identifier in {field}')
        anchors = []
        seen = set()
        for i, item in enumerate(data['anchors']):
            points = tuple(item['points'])
            if len(points) != 3 or any(type(p) is not int for p in points) or not 0 <= points[0] < points[1] < points[2] < 16:
                raise ValueError(f'Anchor {i} needs three strictly increasing points from 0 through 15')
            if points in seen or type(item['sign']) is not bool:
                raise ValueError(f'Duplicate triple or invalid Boolean sign in anchor {i}')
            witness = item['witness']
            if not isinstance(witness, str) or not witness.strip() or '\n' in witness:
                raise ValueError(f'Anchor {i} needs a single Lean witness expression')
            seen.add(points)
            anchors.append(Anchor(points, item['sign'], witness))
        if not all(isinstance(line, str) and line.strip() and '\n' not in line for line in data['adapter_lines']):
            raise ValueError('Each adapter entry must be one Lean tactic line')
        return cls(**{key: data[key] for key in ('problem', 'declaration', 'target', 'module', 'namespace', 'author', 'branch_description')},
                   adapter_lines=tuple(data['adapter_lines']), anchors=tuple(anchors))

    @property
    def anchor_type(self):
        return ' ∧ '.join(f'g {a} {b} {c} = {str(t).lower()}' for a, b, c, t in (anchor.key for anchor in self.anchors)) or 'True'

    @property
    def anchor_evidence(self):
        evidence = [anchor.witness for anchor in self.anchors]
        if not evidence:
            return 'True.intro'
        if len(evidence) == 1:
            return '(' + evidence[0] + ')'
        return '⟨' + ', '.join(evidence) + '⟩'
