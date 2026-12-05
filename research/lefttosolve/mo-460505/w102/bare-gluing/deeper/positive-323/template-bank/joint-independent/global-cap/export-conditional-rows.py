"""Export canonical signed rows in every mandatory support under a fixed starting host."""
import base64
import json
from pathlib import Path
import runpy
import sys

def main(catalogue,domains,geometry,destination):
    spec=json.loads(Path(catalogue).read_bytes())
    prior=json.loads(Path(domains).read_bytes())['prefixes'][0]
    if [(x['support'],x['id']) for x in prior['fixed']] != [(27,10)]:
        raise ValueError('Expected fixed signed host (27,10)')
    g=runpy.run_path(geometry)
    occupied,native=g['initial'](spec['coordinate_catalogue'])
    with Path(destination).open('w') as out:
        for support,expected,bits in prior['allowed_by_support']:
            if expected==0:continue
            mask=base64.b64decode(bits); count=0
            for i,(_,cells) in enumerate(g['placements'](*native[support],occupied),1):
                if (i-1)//8>=len(mask) or not mask[(i-1)//8]&(1<<((i-1)%8)):continue
                print(support,i,*[v for cell in sorted(cells) for v in cell],file=out)
                count+=1
            if count!=expected:
                raise ValueError((support,expected,count))
if __name__=='__main__':main(*sys.argv[1:])
