from pathlib import Path
import argparse,re,sys,subprocess,shutil
p=argparse.ArgumentParser(description='Reproduce grouped endpoint modules with minimal system imports and an explicit anchor-equality bridge.')
p.add_argument('anchor',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
here=Path(__file__).resolve().parent;d=a.output;d.mkdir(parents=True,exist_ok=True)
src=d/'generated-products'
subprocess.run([sys.executable,str(here/'generate-product-endpoints.py'),str(a.anchor),str(src),'--first','0'],check=True)
digits=re.search(r'def anchor : Nat := (0x[0-9a-f]+)',a.anchor.read_text())[1]
(d/'EndpointAnchor.lean').write_text('prelude\nimport Init.Data.Nat.Basic\n\nnamespace W388SmallEndpoint\n\ndef anchor : Nat := '+digits+'\n\nend W388SmallEndpoint\n',newline='\n')
s=(here/'EndpointProduct.lean').read_text()
(d/'EndpointProductNarrow.lean').write_text('prelude\n'+s.replace('namespace W388EndpointProduct','namespace W388SmallEndpointProduct').replace('end W388EndpointProduct','end W388SmallEndpointProduct'),newline='\n')
for i in range(26):
 n=f'EndpointRow{i:03d}';s=(src/(n+'.lean')).read_text().replace('import Bit10070Anchor','prelude\nimport EndpointAnchor').replace('import EndpointProduct\n','import EndpointProductNarrow\n').replace('namespace W388BitNumerical10070.','namespace W388SmallEndpoint.').replace('end W388BitNumerical10070.','end W388SmallEndpoint.').replace('open W388BitCover W388EndpointProduct','open W388BitCover W388SmallEndpointProduct')
 (d/(n+'.lean')).write_text(s,newline='\n')
s=(src/'ordinary-row-data/EndpointPair.lean').read_text()
(d/'EndpointPairNarrow.lean').write_text('prelude\n'+s.replace('W388BitNumerical10070','W388SmallEndpoint'),newline='\n')
(d/'EndpointAnchorEquality.lean').write_text('''prelude
import EndpointAnchor
import Bit10070Anchor

namespace W388BitNumerical10070

theorem endpoint_anchor_eq : W388SmallEndpoint.anchor = anchor := rfl

#print axioms endpoint_anchor_eq

end W388BitNumerical10070
''',newline='\n')
(d/'EndpointPair.lean').write_text('''prelude
import EndpointPairNarrow
import EndpointAnchorEquality

namespace W388BitNumerical10070

theorem endpointLeft : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ anchor := by
  simpa only [endpoint_anchor_eq] using W388SmallEndpoint.endpointLeft

theorem endpointRight : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ (anchor + 760696) := by
  simpa only [endpoint_anchor_eq] using W388SmallEndpoint.endpointRight

#print axioms endpointLeft
#print axioms endpointRight

end W388BitNumerical10070
''',newline='\n')
