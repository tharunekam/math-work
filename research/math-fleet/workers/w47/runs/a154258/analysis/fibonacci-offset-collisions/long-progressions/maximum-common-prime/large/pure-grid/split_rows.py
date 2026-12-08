from pathlib import Path
p=Path(__file__).parent
def cases(k,n):
 return '  obtain '+' | '.join(['rfl']*n)+' : '+' ∨ '.join(f'{k}={i}' for i in range(n))+' := by omega'
for ph in range(2):
 ns=f'A154258.PureGrid.P{ph}'
 for i in range(300):
  lines=[f'import PureP{ph}Data','import PureGridSlices','set_option maxHeartbeats 0','set_option maxRecDepth 200000','set_option Elab.async false',f'namespace {ns}']
  for b in range(30):
   lines+=[f'private theorem checked_{i}_{b} : labelChunk tree {ph} {i} {b} = true := by decide +kernel']
  lines += [f'theorem checkedRow{i} (j : Fin 300) : labelOK tree {ph} {i} j.val=true := by','  apply row_of_chunks _ j','  intro b','  obtain ⟨k,hk⟩ := b',cases('k',30)]+[f'  · exact checked_{i}_{b}' for b in range(30)]+[f'#print axioms checkedRow{i}',f'end {ns}','']
  (p/f'PureP{ph}Row{i:03}.lean').write_text('\n'.join(lines))
 for b in range(30):
  lines=[*[f'import PureP{ph}Row{10*b+u:03}' for u in range(10)],f'namespace {ns}',f'theorem block{b:02} (u : Fin 10) (j : Fin 300) : labelOK tree {ph} ({10*b}+u.val) j.val=true := by','  obtain ⟨k,hk⟩ := u',cases('k',10)]+[f'  · exact checkedRow{10*b+u} j' for u in range(10)]+[f'#print axioms block{b:02}',f'end {ns}','']
  (p/f'PureP{ph}B{b:02}.lean').write_text('\n'.join(lines))
