"""Build and run the bounded cap-17 minimum-link generator used in the cap-34 census."""
from pathlib import Path
import subprocess
folder = Path(__file__).resolve().parent
original = folder.parent / "nine-vertex-peeling" / "five_set_all_grounds.cjs"
s=original.read_text()
old="if(k===cap||singles.length>4*(cap-k))continue;"
new=old+"""
   const disjoint=[];
   for (const q of singles) if(disjoint.every(r=>size(r|q)>4)) disjoint.push(q);
   if(disjoint.length>cap-k)continue;
"""
assert s.count(old)==1
s=s.replace(old,new)
old="for(const t of cand)states[k+1].add(key([...H,t],v));"
new="""for(const t of cand){
    let delta=0;
    for(const j of bits(t)){const d=nr.get(t^(1<<j))||0;delta+=d===0?1:d===1?-1:0;}
    if(singles.length+delta<=4*(cap-k-1))states[k+1].add(key([...H,t],v));
   }"""
assert s.count(old)==1
s=s.replace(old,new).replace(" }\n // Any closed disconnected","  states[k].clear();\n }\n // Any closed disconnected")
assert 'states[k].clear()' in s
Path("closed_links_bounded.cjs").write_text(s)
program = 'const {closedLinks}=require("./closed_links_bounded.cjs");for(const x of closedLinks(9,17))if(x.length>=8)console.log("10 "+x.join(" "));'
subprocess.run(["node", "--max-old-space-size=768", "-e", program], check=True)
