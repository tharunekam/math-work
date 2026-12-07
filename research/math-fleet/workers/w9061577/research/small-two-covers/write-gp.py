#!/usr/bin/env python3
"""Create a PARI/GP input to find rational points on the certified short models."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("height", type=int)
parser.add_argument("--j", type=int, action="append", default=[])
parser.add_argument("--first", action="store_true", help="request one affine point per form")
args = parser.parse_args()
if args.height < 1:
    parser.error("height must be positive")

print(r"""w77Model(j,idx,F,G,B,H,flag)={
  my(E=ellinit([-36*j^2,216*j^3*(210768-2*j^3+2*j)]), f=Pol(F),g=Pol(G), w);
  my(L=hyperellratpoints(f,H,flag));
  for(i=1,#L,
    my(t=L[i][1],y=L[i][2]);
    if(y>0 || (flag && y!=0),
      my(X=subst(g,'x,t)/(B*y^2),Y);
      if(!issquare(X^3+E.a4*X+E.a6,&Y),error("covariant image"));
      print(["point",j,idx,t,[X,Y]])
    )
  );
  if(issquare(F[1],&w) && w,
    my(X=G[1]/(B*F[1]),Y);
    if(!issquare(X^3+E.a4*X+E.a6,&Y),error("point at infinity image"));
    print(["point",j,idx,"infinity",[X,Y]])
  );
};""")
for row in json.loads(Path(__file__).with_name("forms.json").read_text()):
    if args.j and row["j"] not in args.j:
        continue
    vector = lambda values: "[" + ",".join(values) + "]"
    print(f"w77Model({row['j']},{row['id']},{vector(row['F'])},{vector(row['G'])},{row['B']},{args.height},{int(args.first)});")
