"""Translate exact mixed-pair fourth hits into the standard marked chart coordinates."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
from marked_census import read_census
from catalog_external_seeds import normalize
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--reports',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args()
    gs,_=read_census(o.census);rows={}
    for f in o.reports:
        for gid,t,hi,curve,code in json.loads(f.read_bytes())['near_rows']:
            t=F(t);g=gs[gid];cols=[F(z*z) for z in g['roots']];assert t not in g['known'] and len(hi)==4 and [j for j,x in enumerate(cols) if rational_square(t+x)]==hi
            tag=(gid,t)
            if tag in rows:continue
            rows[tag]=normalize([*g['known'],t],[cols[k] for k in hi],dict(source='two additional elliptic points and one marked translate',grid=gid,source_compact_roots=g['roots'],additional_offset=str(t),matching_columns=hi,curve=curve,point_expression=code))
    o.out.write_text(json.dumps(list(rows.values()),separators=(',',':'))+'\n');print('distinct observations',len(rows))
if __name__=='__main__':main()
