from pathlib import Path
from hashlib import sha256
q=Path(__file__).resolve().parent
p='Erdos64.erdos_64.R1.H1.R1.H2.R3.H1'
body=(q/'Interface.lean').read_text()+'\n'+(q/'Completion.lean').read_text()+'\n'+(q/'Extraction.lean').read_text().removeprefix('import Completion\n')+'\n'+'theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1 := W405.extraction\n'
f=q/(p+'.lean');f.write_text(body);print(f.name,len(body.encode()),sha256(body.encode()).hexdigest())
