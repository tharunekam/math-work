"""Fuse only the exact physical catalogue dependencies used by selected genuine RUP pages."""
from pathlib import Path
import argparse, json, re
p=argparse.ArgumentParser()
p.add_argument("source",type=Path)
p.add_argument("catalogue",type=Path)
p.add_argument("dest",type=Path)
p.add_argument("pages",nargs="+",type=int)
p.add_argument("--size",type=int,default=32)
args=p.parse_args()
src,cat,dst=args.source.resolve(),args.catalogue.resolve(),args.dest.resolve()
dst.mkdir(parents=True,exist_ok=True)

def lines_at(path):
    return path.read_text().splitlines()

def body(lines):
    return lines[lines.index("")+1:]

def save(name,lines):
    (dst/(name+".lean")).write_text("\n".join(lines)+"\n")

nums={}
links={}
all_masks=set()
all_inputs=set()
for page in args.pages:
    n="GNumeric%04d"%page
    l="GLink%04d"%page
    nums[n]=body(lines_at(src/(n+".lean")))
    links[l]=body(lines_at(src/(l+".lean")))
    all_masks.update(map(int,re.findall(r"\bm(\d+)\b","\n".join(nums[n]))))
    all_inputs.update(map(int,re.findall(r"\binit(\d+)\b","\n".join(links[l]))))
masks={}
for group in sorted({g//1024 for g in all_masks}):
    for line in lines_at(cat/("GMask%03d.lean"%group)):
        m=re.match(r"def m(\d+) : Nat :=",line)
        if m and int(m[1]) in all_masks:
            masks[int(m[1])]=line
assert masks.keys()==all_masks
save("PilotMasks",["import Init","","namespace Green17GlobalMasks"]+[masks[g] for g in sorted(masks)]+["end Green17GlobalMasks"])
inits={}
for group in sorted({g//80 for g in all_inputs}):
    for i,line in enumerate(rows:=lines_at(src/("GInitial%03d.lean"%group))):
        m=re.match(r"private def local(\d+) :",line)
        if m and int(m[1]) in all_inputs:
            inits[int(m[1])]=rows[i:i+4]
assert inits.keys()==all_inputs
order=["PilotMasks"]
init_modules={}
ids=sorted(all_inputs)
for start in range(0,len(ids),args.size):
    gs=ids[start:start+args.size]
    module="PilotInitial%03d"%(start//args.size)
    send=["import GlobalVars","import PilotMasks","","namespace Green17GlobalDerivation","open Std.Sat Green17Prefix204 Green17GlobalMasks Green17Direct204 Green17PackedRup","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]
    for g in gs:
        init_modules[g]=module
        send+=inits[g]
    save(module,send+[f"#print axioms init{gs[-1]}","end Green17GlobalDerivation"])
    order.append(module)
for page in args.pages:
    n="GNumeric%04d"%page
    l="GLink%04d"%page
    save(n,["import ScheduledRup","import PilotMasks",""]+nums[n])
    imports=[x for x in lines_at(src/(l+".lean")) if x.startswith("import ") and not x.startswith("import GInitial")]
    need=sorted({init_modules[int(g)] for g in re.findall(r"\binit(\d+)\b","\n".join(links[l]))})
    save(l,imports+["import "+m for m in need]+[""]+links[l])
    order.extend([n,l])
for obj in cat.glob("*.olean"):
    if not (dst/obj.name).exists():
        (dst/obj.name).symlink_to(obj)
for f in ["check_core.py"]:
    if not (dst/f).exists():
        (dst/f).symlink_to(cat/f)
(dst/"order.json").write_text(json.dumps(order,indent=2)+"\n")
print({"pages":args.pages,"mask_declarations":len(masks),"input_declarations":len(inits),"order":order},flush=True)
