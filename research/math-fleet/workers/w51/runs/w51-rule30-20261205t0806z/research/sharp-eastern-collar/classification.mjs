// Exact finite classification of prescriptions from the first 22 eastern cells.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const exceptions = [8,10,16,20];
const witnesses = [{"q":[1],"tail":[],"t":1},{"q":[2],"tail":[],"t":3},{"q":[3],"tail":[],"t":3},{"q":[4],"tail":[],"t":7},{"q":[5],"tail":[],"t":7},{"q":[6],"tail":[],"t":7},{"q":[7],"t":79,"tail":[24]},{"q":[9],"tail":[],"t":15},{"q":[11],"tail":[],"t":19},{"q":[12],"tail":[],"t":71},{"q":[13],"t":83,"tail":[24,29]},{"q":[14],"tail":[],"t":23},{"q":[15],"tail":[],"t":31},{"q":[17],"tail":[],"t":39},{"q":[18],"tail":[],"t":59},{"q":[19],"tail":[],"t":55},{"q":[21],"tail":[],"t":55},{"q":[22],"tail":[],"t":63},{"q":[8,16],"t":39,"tail":[]},{"q":[8,20],"t":63,"tail":[]}];
const bits = (xs) => xs.reduce((v,j) => v + 2**(j-1),0);
const toggle = (x,j) => x ^ 2**(j-1);

function build(mode) {
  const phases = Array.from({length:4},()=>new Set());
  const seeds = [];
  for (let m=0;m<10;m++) {
    const a=m>=8, b=(m%2)===1, c=m<8 && (m&2)!==0, d=m<8 && (m&4)!==0;
    if (mode==="8,10" && (c||d) || mode==="10,16,20" && a) continue;
    let low=32;
    [a,b,c,d].forEach((yes,i)=>{if(yes)low=toggle(low,exceptions[i]);});
    for (let outer=0;outer<16;outer++) seeds.push([0,low+outer*2**22]);
  }
  const queue=seeds.slice();
  for (const [,x] of seeds) phases[0].add(x);
  function advance(x,p,e) {return (((x<<1)|(p%2))^(x|(x>>1)|(e<<25))) & (2**26-1);}
  for (let i=0;i<queue.length;i++) {
    const [p,x]=queue[i],next=(p+1)%4;
    for(const e of [0,1]){
      const y=advance(x,p,e);
      if(!phases[next].has(y)){phases[next].add(y);queue.push([next,y]);}
    }
  }
  const seedSet = new Set(seeds.map(v=>v[1])), states=seeds.slice();
  for(let p=0;p<4;p++)for(const x of [...phases[p]].sort((a,b)=>a-b))
    if(p!==0||!seedSet.has(x))states.push([p,x]);
  const index=Array.from({length:4},()=>new Map());
  states.forEach(([p,x],i)=>index[p].set(x,i));
  const records=[], raw=Buffer.alloc(states.length*7);let checks=0,white=0;
  for(const [i,[p,x]] of states.entries()){
    if(p%2===0){white++;if((x&1)!==Number(p===2))throw Error("White-phase output conflict");}
    const children=[];
    for(const e of [0,1]){
      const y=advance(x,p,e),q=(p+1)%4, child=index[q].get(y);
      if(child===undefined)throw Error("Unclosed successor");
      for(let j=0;j<26;j++){
        const l=j===0?p%2:Math.floor(x/2**(j-1))%2;
        const c=Math.floor(x/2**j)%2;
        const r=j===25?e:Math.floor(x/2**(j+1))%2;
        if((l!==Number(Boolean(c||r)))!==(Math.floor(y/2**j)%2===1))throw Error("Scalar transition mismatch");
        checks++;
      }
      children.push(child);
    }
    const row=BigInt(x)|(BigInt(p)<<26n)|(BigInt(children[0])<<28n)|(BigInt(children[1])<<41n);
    records.push(row);
    for(let j=0;j<7;j++)raw[7*i+j]=Number((row>>BigInt(8*j))&255n);
  }
  return {records,report:{states:states.length,phases:phases.map(s=>s.size),seeds:seeds.length,white,physical_bit_checks:checks,
    record_sha256:createHash("sha256").update(raw).digest("hex")}};
}

function physical(w) {
  const horizon=w.t+1,n=2*horizon+1;
  const east=new Set([6,...w.tail]);
  for(const j of w.q)if(east.has(j))east.delete(j);else east.add(j);
  const initial=x=> x<=0? -x<horizon&&(-x)%7===1:east.has(x);
  const seed=Array.from({length:n},(_,j)=>initial(j-horizon));
  let row=seed.slice(), trace=[];
  for(let t=0;t<=w.t;t++){
    trace.push(row[horizon-t]);
    row = row.slice(1,-1).map((c,i)=>row[i]!==Boolean(c||row[i+2]));
  }
  let first=trace.findIndex((c,t)=>c!==(t%2===1));
  if(first!==w.t)throw Error("Physical witness failed: "+w.q);
  for(let j=0;j<horizon;j++)if(initial(-j)!==(j%7===1))throw Error("Wrong western prefix");
  for(let j=1;j<=22;j++)if((initial(j)!==(j===6))!==w.q.includes(j))throw Error("Wrong eastern defect");
  return {...w,western_prefix:horizon,center_at_failure:Number(trace[first])};
}

function main() {
  const required=[...Array(22)].map((_,i)=>i+1).filter(j=>!exceptions.includes(j));
  const w=witnesses.map(physical), masks=w.map(t=>bits(t.q));
  const all=2**22-1, maxA=bits([8,10]),maxB=bits([10,16,20]);
  let sufficient=0;
  for(let mask=0;mask<=all;mask++){
    const free=all^mask;
    const positive=((free&~maxA)===0)||((free&~maxB)===0);
    const negative=masks.some(f=>!(f&mask));
    if(positive===negative)throw Error("Failure to classify mask "+mask);
    if(positive)sufficient++;
  }
  const ans={allowed_free_sets:[[8,10],[10,16,20]],individually_required:required,
    prescribed_masks:all+1,sufficient_masks:sufficient,
    closures:Object.fromEntries(["8,10","10,16,20","union"].map(mode=>[mode,build(mode).report])),
    counterexamples:w};
  const serialized=JSON.stringify(ans,null,2)+"\n";
  if(process.argv[2]){
    if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==serialized)throw Error("Audit mismatch");
  }else{process.stdout.write(serialized);}
}
export { build };
import { pathToFileURL } from "node:url";
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href)main();
