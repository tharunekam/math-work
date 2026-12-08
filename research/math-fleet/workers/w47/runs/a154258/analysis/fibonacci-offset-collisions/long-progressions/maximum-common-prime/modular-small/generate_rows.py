from pathlib import Path
import sys

p = Path(sys.argv[1])
p.mkdir(parents=True,exist_ok=True)
ns = 'A154258.MaximumCommonPrime.Positive'
for s in range(91):
    for b in range(6):
        filename = f'PositiveMaskR{s:02}C{b}'
        lines = ['import PositiveMaskSlices', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', f'namespace {ns}',
                 f'theorem mask_{s}_{b} : slice {s} {b}=true := by decide +kernel',
                 f'#print axioms mask_{s}_{b}',f'end {ns}','']
        (p/(filename+'.lean')).write_text('\n'.join(lines))
    lines = [f'import PositiveMaskR{s:02}C{b}' for b in range(6)]
    lines.extend([f'namespace {ns}',f'theorem positive_row_{s} (j : Fin 46) : entryB {s} j.val = true := by',
                  '  apply from_slices _ j', '  intro b', '  obtain ⟨k,hk⟩ := b',
                  '  obtain rfl | rfl | rfl | rfl | rfl | rfl : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega'])
    lines.extend(f'  · exact mask_{s}_{b}' for b in range(6))
    lines.extend([f'#print axioms positive_row_{s}',f'end {ns}',''])
    (p/f'PositiveMaskRow{s:02}.lean').write_text('\n'.join(lines))
for b in range(13):
    indices=list(range(7*b,7*b+7))
    lines=[f'import PositiveMaskRow{s:02}' for s in indices]
    lines.extend([f'namespace {ns}',f'theorem block_{b} (a : Fin 7) (j : Fin 46) : entryB ({7*b}+a.val) j.val = true := by',
                  '  obtain ⟨i, hi⟩ := a', '  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :',
                  '      i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega'])
    lines.extend(f'  · exact positive_row_{s} j' for s in indices)
    lines.extend([f'#print axioms block_{b}',f'end {ns}',''])
    (p/f'PositiveSmall{b:02}.lean').write_text('\n'.join(lines))
