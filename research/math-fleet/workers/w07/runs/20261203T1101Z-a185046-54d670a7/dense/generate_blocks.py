from pathlib import Path
p = Path(__file__).resolve().parent
lines = ['namespace A185046', '', 'def otherMask (start : ℕ) : ℕ := cubeMask start ||| A185Tail.mask start width', '', 'set_option maxRecDepth 120000 in', 'set_option maxHeartbeats 0 in', 'theorem denseBlocks (b : Fin 39) :', '    coveredBlock (b.val * width) (otherMask (b.val * width)) = true := by']

def emit(lo, hi, indent):
    if hi == lo + 1:
        lines.extend([indent + f'have hb : b.val = {lo} := by omega',
                      indent + 'rw [hb]', indent + 'decide +kernel'])
    else:
        middle = (lo + hi)//2
        lines.append(indent + f'by_cases h{middle} : b.val < {middle}')
        for start, end in [(lo, middle),(middle, hi)]:
            lines.append(indent + '·')
            emit(start, end, indent + '  ')

lines.append('  have hbnd := b.isLt')
emit(0,39,'  ')
lines.extend(['','end A185046',''])
(p/'DenseBlocks.part').write_text('\n'.join(lines))
