from pathlib import Path
import re
root=Path(__file__).resolve().parent
target=root/'submission'/'proofs'/'oeis-a059958.R1.H2.R1.H2.lean'
target.parent.mkdir(parents=True,exist_ok=True)
transport=(root/'ParentTransport.lean').read_text()
parts=[transport.split('#print')[0].rstrip()]
for file in ['Residues','Modular','Tree','FullPartition']:
    s=(root/(file+'.lean')).read_text()
    s=re.sub(r'^import [^\n]+\n','',s,flags=re.M)
    s=re.sub(r'\bRecordSearch\b','A059958Core',s)
    s=re.sub(r'\bScreen\b','A059958Residues',s)
    s=re.sub(r'\bModularSearch\b','A059958ModularSearch',s)
    s=re.sub(r'\bSearchPartitions\b','A059958Partitions',s)
    if file=='FullPartition':
        s='''/- The prime-search tree is split at explicit partial products. Each terminal
case is checked by the kernel. Each internal case applies the two-branch
theorem for choosing or skipping its next prime. -/\n'''+s
    parts.append(s.strip())
parts.append('''theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 :=
  A059958Core.transferRegistered A059958Partitions.complete''')
text='\n\n'.join(parts)+'\n'
text=text.replace('\n\nnamespace A059958Core','\n\n/- The registered prime-support search credits @anywheredoor for the sorted-product pruning argument. -/\nnamespace A059958Core',1)
target.write_text(text)
print(target,len(text.encode()))
