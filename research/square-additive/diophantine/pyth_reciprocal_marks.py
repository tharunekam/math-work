"""Construct and independently recheck the reciprocal orientation of a square-legged rectangle."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
from catalog_external_seeds import normalize
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args();out=[]
    for chart in json.loads(o.input.read_bytes())['charts']:
        ll=[0,*[1/F(z)**2 for z in chart['five_legs'][1:]]];rr=[0,*[1/F(z)**2 for z in chart['four_legs'][1:]]]
        assert all(rational_square(x+y) for x in ll for y in rr)
        out.append(normalize(ll,rr,dict(source='reciprocal of square-legged chart',source_id=chart['id'])))
    o.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
