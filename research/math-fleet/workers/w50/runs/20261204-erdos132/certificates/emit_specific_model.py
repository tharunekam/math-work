"""Emit a conditional or geometrically bound theorem identifying one exact nine-site model.

The input is the ordinary checked join module for a root. Every listed word
must identify the requested model, and Lean checks the original embedding
certificate as well as its model ID.
"""
import argparse
from pathlib import Path
import re


def render(root, target, join_module, join_source):
    names = [int(i) for i in re.findall(r'^theorem word(\d+) :', join_source, re.MULTILINE)]
    if not names or names != list(range(len(names))):
        raise ValueError('a nonempty consecutively certified list of triangles is required')
    code_match = re.search(r'^abbrev Parent := (\d+)$', join_source, re.MULTILINE)
    if code_match is None:
        raise ValueError('missing six-site parent code')
    words_match = re.search(r'^@\[expose\] def words : List Nat := \[(.*?)\]$', join_source, re.MULTILINE)
    words = [int(w.strip()) for w in words_match.group(1).split(',')] if words_match else []
    if len(words) != len(names) or any((word % 65536) % 5525 != target for word in words):
        raise ValueError('a triangle certificate points to a different target')
    proof = 'rfl'
    for i in reversed(names):
        point = f'Bool.and_eq_true_iff.mpr ⟨rfl, word{i}⟩'
        proof = f'Bool.and_eq_true_iff.mpr ⟨{point},{proof}⟩'
    ns = f'Erdos132.Coverage.SpecificModel.R{root}'
    join = f'Erdos132.Coverage.JoinReplay.R{root}'
    return '\n'.join([
        'module', 'public import ProjectionModelFinish', f'import {join_module}',
        f'import ProjectionLightDischarge{root}', f'import ProjectionNumeric{root}', 'public section', 'namespace '+ns,
        'open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin',
        'open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish',
        'open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell',
        'open '+join, 'set_option maxRecDepth 16384', 'set_option maxHeartbeats 0',
        f'private theorem unique_checked : verifyList (ProjectionModelFinish.check Parent {target})',
        '    (triangles profiles adjacency) words = true := by',
        '  rw [full_join]', '  exact '+proof,
        f'theorem target_has_nine_sites : sites ({target} : Id) = 9 := by decide',
        f'theorem classify (t : Triple) : Forbidden (ambient (codes ({root} : Id)) t) ∨',
        f'    Embeds (model (sites ({target} : Id)) (codes ({target} : Id)))',
        f'      (ambient (codes ({root} : Id)) t) := by',
        f'  letI : ProjectionLight.R{root}.Cert := ProjectionLight.R{root}.verified',
        '  rw [parent_code]',
        f'  exact ProjectionModelFinish.classify Parent {target} profiles adjacency words',
        f'    ProjectionNumeric.R{root}.singles ProjectionNumeric.R{root}.pairs unique_checked t',
        'end '+ns, '#print axioms '+ns+'.classify', ''])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('join', type=Path)
    p.add_argument('root', type=int)
    p.add_argument('target', type=int)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    a.output.write_text(render(a.root, a.target, a.join.stem, a.join.read_text()))
