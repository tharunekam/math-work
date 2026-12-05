import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
import verifier from "../zero/direct/verify_847.cjs";
import { repairBranch61Tables } from "./repair_branch61_tables.mjs";

const { arithmetic } = verifier;
const checked = (path, expected) => {
  const data = readFileSync(path);
  const blob = createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
  if (blob !== expected) throw Error("unexpected immutable positive input");
  return data;
};

function comparePositive(records,old,newc) {
 const nat=v=>BigInt(v),min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const qs=new Set(),calls={congruence:0,charge:0,successor:0},changes=new Map(),sup=new Map(),edges=[],errors=[];let terminal=0,priced=0;
 const exp=z=>z<=127n?7n:z<=8191n?13n:z<=131071n?17n:z<=524287n?19n:z<=2147483647n?31n:z<=2305843009213693951n?61n:89n;
 const table=new Map();
 function ask(q,kind,r){let oldV,newV;if(table.has(q)){[oldV,newV]=table.get(q)}else{oldV=old.fast(q);newV=newc.fast(q);table.set(q,[oldV,newV])}if(kind!=="superset"){qs.add(q);calls[kind]++}if(oldV!==newV){const mp=kind==="superset"?sup:changes;let k=q.toString();if(!mp.has(k))mp.set(k,{q:k,where:new Set(),kinds:new Set()});let e=mp.get(k);e.where.add(r);e.kinds.add(kind)}return newV}
 function canon(t){return[t.level,String(t.b),t.c,String(t.D),t.X.map(String).join(",")].join("|")}
 for(let [ri,row] of records.entries()){let s=row.state,w=row.witness,[b,D,c]=[s.b,s.D,s.c].map(nat),xs=s.X.map(nat),K=3n**(c+1n)*xs.reduce((a,x)=>a*x,1n),er=[];
  if(w.terminal){terminal++;if(2n*K>D)errors.push([ri,"terminal"]);continue}priced++;
  let [z,H,e,M,rate]=[w.z,w.H,w.e,w.scale,w.rate].map(nat),costs=w.costs.map(nat),lim=max(z-1n,H);
  if(new Set(s.X).size!==xs.length||xs.length!==costs.length||!(M>0n&&e>=2n&&H>=2n&&D<=2n*K&&z>=44n&&e===exp(z)&&2n*M<=rate*(H-1n))||xs.some(x=>x<=0n)||costs.some(x=>x*(H-1n)<2n*M))er.push("scalars");
  let t=max(2097153n,min(H,6n*z-1n)),v=3n*((1n<<e)-2n),np=(v+8n*t)*M+(c*rate+costs.reduce((a,x)=>a+x,0n))*t*v,dp=t*v*M,p100=1n<<100n;
  if(!(np*(2n*K)*p100+D*dp*p100+dp*(2n*K)<dp*(2n*K)*p100))er.push("budget");
  let ch=[];const sub=(i,p,charge,skip,count)=>{if(i<xs.length){sub(i+1,p,charge,[...skip,xs[i]],count);if(p*xs[i]<=lim+1n)sub(i+1,p*xs[i],charge+costs[i],skip,count+1);return}
    for(let j=0n,f=1n;j<=c+1n;j++,f*=3n){
      const qc=2n*f*p-1n;if(j>0n&&min(b+1n,z)<=qc&&qc<=lim&&qc%2097152n===1n&&!ask(qc,"congruence",ri))er.push("congruence");
      if(j>c)continue;let amt=j*rate+charge;
      for(let val=2n*f*p,m=2n;val-1n<=lim;val*=2n,m*=2n){let q=val-1n;
        if(q>b)ask(q,"superset",ri);
        if(q<H+1n&&(j!==0n||count)&&2n*M>amt*(q-1n)&&z<=q&&!ask(q,"charge",ri))er.push("charge:"+q);
        if(q>b&&q<z&&q!==23n&&q!==137n&&q!==547n&&!ask(q,"successor",ri))ch.push({level:s.level-1,b:q.toString(),c:Number(c-j),D:(D*m).toString(),X:[q,...skip].sort((a,b)=>a<b?-1:a>b?1:0).map(String)});
      }
    }
  };sub(0,1n,0n,[],0);ch.sort((a,b)=>BigInt(a.b)<BigInt(b.b)?-1:BigInt(a.b)>BigInt(b.b)?1:0);const eq=ch.map(canon).join("\n")===w.children.map(canon).join("\n");if(!eq)er.push("children:"+ch.length+"/"+w.children.length);if(er.length)errors.push([ri,s.b,er.slice(0,4)]);edges.push(...ch.map(canon));
 }
 const ser=m=>[...m.values()].map(o=>({q:o.q,rows:[...o.where],uses:[...o.kinds]}));
 return {total:records.length,priced,terminal,edges:edges.length,errors,actual_changed:ser(changes),all_possible_changed:ser(sup),calls,distinct_actual_queries:qs.size,distinct_all_queries:table.size};
}

export function replayPositive(repository, source) {
  const legacy = join(repository, "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate");
  const zipped = checked(join(legacy, "numerical/hosted-evidence/47-boundaries/positive.jsonl.gz"),
    "7942d5a1596d940563df5e39507669be70f31721");
  const records = gunzipSync(zipped).toString("utf8").trim().split("\n").map(line => JSON.parse(line));
  if (records.length !== 3972) throw Error("incomplete positive catalogue");
  const initial = {"state":{"level":46,"b":43,"c":2,"D":16777216,"X":[13,19,31,43]},"witness":{"z":128,"H":512,"e":13,"scale":16777216,"rate":176603,"costs":[65665,223697,65665,65665],"children":[{"level":45,"b":47,"c":1,"D":268435456,"X":[13,19,31,43,47]},{"level":45,"b":61,"c":2,"D":33554432,"X":[13,19,43,61]},{"level":45,"b":71,"c":0,"D":134217728,"X":[13,19,31,43,71]},{"level":45,"b":103,"c":2,"D":134217728,"X":[19,31,43,103]},{"level":45,"b":113,"c":1,"D":33554432,"X":[13,31,43,113]},{"level":45,"b":127,"c":2,"D":2147483648,"X":[13,19,31,43,127]}]}};
  const before = arithmetic(source);
  const after = arithmetic(repairBranch61Tables(source));
  const result = comparePositive([initial, ...records], {fast: before.comp}, {fast: after.comp});
  if (result.priced !== 3268 || result.terminal !== 705 || result.edges !== 8935 ||
      result.errors.length || result.actual_changed.length || result.all_possible_changed.length) {
    throw Error("positive replay mismatch: " + JSON.stringify(result));
  }
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [repository, source] = process.argv.slice(2);
  if (!repository || !source) throw Error("usage: node replay_positive_tables.mjs REPO ORIGINAL_COMPACT_PROOF.lean");
  console.log(JSON.stringify(replayPositive(repository, readFileSync(source, "utf8")), null, 2));
}
