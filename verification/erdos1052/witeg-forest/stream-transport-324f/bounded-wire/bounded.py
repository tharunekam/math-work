"""Produce separately checked row facts for a physical archive block."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tables'))
from certify import xs

def wire_source(i,group,explicit=False):
    mod=f'WitegTableShard{i:02}'
    text='~'.join(r['stream'] for r in group)
    lines=[f'import {mod}','import StreamPieces324f',f'namespace {mod}', 'open StreamPieces324f StreamAsciiSplit324f',
           'set_option maxRecDepth 200000','set_option maxHeartbeats 0']
    for j,r in enumerate(group):
        lines += [f"private def fragment{j} : List Char := "+xs(r['stream']),
                  f'private theorem fragment_ok{j} : Piece fragment{j} "{r["stream"]}" := ⟨rfl,rfl,rfl⟩']
    names=[f'fragment{j}' for j in range(len(group))]
    tail='['+','.join(names[1:])+']'
    args=' '.join(['pieces_ok'])
    proof='Pieces.nil'
    for j in reversed(range(len(group))):proof=f'Pieces.cons fragment_ok{j} ({proof})'
    lines += [f'private theorem pieces_ok : Pieces (fragment0::{tail}) streams := {proof}']
    if explicit:
        lines += ['private def characters : List Char := '+xs(text),
                  f'private theorem literal_chars : "{text}" = String.ofList characters := rfl',
                  f'private theorem layout_chars : characters = glue fragment0 {tail} := rfl',
                  f'private theorem content : "{text}" = String.ofList (glue fragment0 {tail}) := literal_chars.trans (congrArg String.ofList layout_chars)']
    else:
        lines += [f'private theorem content : "{text}" = String.ofList (glue fragment0 {tail}) := by rfl']
    lines += [f'theorem archived : ("{text}" : String).splitOn "~" = streams :=',
              f'  StreamPieces324f.archived _ _ _ _ content pieces_ok','#print axioms archived',f'end {mod}']
    return '\n'.join(lines)+'\n'
