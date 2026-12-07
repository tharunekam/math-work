"""Serialize the signed mark catalogue into the exact inputs used by the arc filter."""
import sys
import importlib.util
from argparse import Namespace
from pathlib import Path
from itertools import product
m=Path(__file__).with_name("solve-native-selected.py")
s=importlib.util.spec_from_file_location("native",m);mod=importlib.util.module_from_spec(s);s.loader.exec_module(mod)
a=Namespace(domain="domain.u16",marks="simultaneous-913.tsv",pivot=913,signed="D112-signed.txt",forced="D112-compulsory-host.txt")
geoms,groups,anchors=mod.load_inputs(a)
base=[]
for g,values in sorted(groups.items()):
    if len({h for h,q in values})==1: base.append(sorted(values))
models=set()
for tup in product(*base):
    if len({h:q for h,q in tup})==len(set(tup)):models.add(tuple(sorted(set(tup))))
with open("913-arc-input.txt","w") as out:
    print("anchors",*sorted(anchors),file=out)
    for g,values in sorted(groups.items()):
        for h,q in sorted(values):
            print("mark",g,h,q,*geoms[h],file=out)
    for model in sorted(models):
        print("base",*(str(h)+" "+str(q) for h,q in model),file=out)
