const fs=require("node:fs");
const path=require("node:path");
const source=fs.readFileSync(path.join(__dirname,"PairCoverStandalone.lean"),"utf8");
const rows=[];
const regex=/^  \((\d+), (\d+), \[(.*?)\]\)[,\]]/gm;
for(const m of source.matchAll(regex)) {
  const edges=Array.from(m[3].matchAll(/\((\d+), (\d+)\)/g),q=>[Number(q[1]),Number(q[2])]);
  rows.push({word:Number(m[1]),cut:Number(m[2]),edges});
}
if(rows.length!==571||new Set(rows.map(r=>r.word)).size!==571)throw Error("wrong literal rows");
const cap=new Map([[24,14],[26,15],[27,16],[29,17]]);
const present=(w,i)=>i>=0&&i<45&&Math.floor(w/2**i)%2===1;
let branches=0,maxBound=0;
for(const row of rows) {
  const live=[];
  for(let j=0;j<row.cut;j++) {
    const r=45+j;let forced=false;
    for(let d=1;3*d<=r;d++)if(present(row.word,r-d)&&present(row.word,r-2*d)&&present(row.word,r-3*d)){forced=true;break;}
    if(!forced)live.push(r);
  }
  for(const [r,d] of row.edges) {
    if(!(d>0&&r+d<90&&present(row.word,r-d)&&present(row.word,r-2*d)))throw Error("invalid crossing progression");
  }
  for(let b=0;b<2**row.edges.length;b++) {
    const off=new Set(row.edges.map(([r,d],i)=>(b&1<<i)?r+d:r));
    const price=cap.get(45-row.cut)+live.filter(q=>!off.has(q)).length;
    if(!(price<=17))throw Error("certificate exceeds 17 at "+row.word);
    branches++;maxBound=Math.max(maxBound,price);
  }
}
if(branches!==2252||maxBound!==17)throw Error("terminal aggregate differs");
console.log(JSON.stringify({positive_cores:rows.length,terminal_branches:branches,max_terminal_charge:maxBound}));
