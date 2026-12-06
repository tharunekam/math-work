import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { auditSubset } from "./audit_subset_source.mjs";

function auditPackedActions(original,distance) {
  const units=0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001n, high=0x20000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000n, low=0x1fffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffffn, gather=0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001n, mask=2097151n;
  const nonempty=matrix=>Number(((((matrix+low)&high)>>21n)*gather>>420n)&mask);
  const drop=matrix=>matrix&((matrix|high)-units);
  const row=(matrix,i)=>Number((matrix>>BigInt(22*i))&mask);
  const bits=(mask,width=21)=>{const out=[];while(mask&&out.length<width){out.push(31-Math.clz32(mask&-mask));mask&=mask-1}return out};
  const counted={rows:0,extensions:0,crowd:0,full:0,square:0,residual:0,old_neighbor_arrays:0};
  let source,old,matrix;
  function reason(center,neighbors,mark) {
    if(mark&&center<2&&neighbors.length>=3)return [1,center,...neighbors.slice(0,3)];
    if(!mark&&neighbors.length>=4&&neighbors[0]<2)return [2,center,...neighbors.slice(0,4)];
    return null;
  }
  function slow(p,j){
    const adj=u=>old[u]??[],aug=(u,v)=>[...new Set([...adj(u),v])].sort((x,y)=>x-y);
    const left=aug(p,j),right=aug(j,p);
    const forced=reason(p,left,true)??reason(j,right,true)??reason(p,left,false)??reason(j,right,false);
    if(forced)return forced;
    for(const a of adj(p))if(a!==j)for(const b of adj(j)) {
      if(b!==p&&adj(a).includes(b))return [3,p,a,b,j];
    }
    return [0];
  }
  function fast(p,j){
    const a=row(matrix,p),b=row(matrix,j),left=bits(a|(1<<j),4),right=bits(b|(1<<p),4);
    const forced=reason(p,left,true)??reason(j,right,true)??reason(p,left,false)??reason(j,right,false);
    if(forced)return forced;
    const other=b&~(1<<p);
    for(const k of bits(a&~(1<<j))){
      const common=other&row(matrix,k);
      if(common)return [3,p,k,31-Math.clz32(common&-common),j];
    }
    return [0];
  }
  const replay=auditSubset(original,distance,{sharedLayers:true,onRowInput(i,s){
    source=s;old=Array.from({length:s.n},()=>[]);matrix=0n;
    for(let a=0;a<s.n;a++)for(let b=0;b<a;b++)if((s.graph>>BigInt(a*(a-1)/2+b))&1n){
      old[a].push(b);old[b].push(a);
      matrix|=(1n<<BigInt(22*a+b))|(1n<<BigInt(22*b+a));
    }
    const once=drop(matrix),done=(nonempty(once)&3)|(nonempty(drop(once))&2097148);
    const candidates=bits(((1<<s.n)-1)&~done);
    const originalCandidates=old.flatMap((xs,i)=>xs.length<(i<2?2:3)?[i]:[]);
    if(JSON.stringify(candidates)!==JSON.stringify(originalCandidates)||!candidates.includes(s.pivot))throw Error("packed degree thresholds changed");
    for(let v=0;v<s.n;v++)if(JSON.stringify(old[v])!==JSON.stringify(bits(row(matrix,v))))throw Error("packed neighborhoods changed");
    counted.rows++;counted.old_neighbor_arrays+=old.length;
  },onExtension(i,host,j){
    const reference=slow(source.pivot,j),compact=fast(source.pivot,j);
    if(JSON.stringify(reference)!==JSON.stringify(compact))throw Error("local ring or degree witness changed");
    if(JSON.stringify(bits(host[j]))!==JSON.stringify(bits(row(matrix,j)|(1<<source.pivot))))throw Error("fresh vertex degree changed");
    counted.extensions++;counted[["residual","crowd","full","square"][reference[0]]]++;
  }});
  if(replay.rows!==counted.rows||replay.branch_witnesses!==counted.extensions)throw Error("incomplete graph comparison");
  return counted;
}

const render = (source,d)=>{const old=d===4?"sharedAutomaticActions":"sharedRanklessActions";let local=source.replace("import ExplicitGraphCore","import PackedGraphLookup").replace("private def fields (i : ℕ) : DecodedGraph :=","private def fields (i : ℕ) : PackedRowFields :=").replace("  subsetRowFields 21 ","  packedRowFields 21 ");const from=old+" i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual",to="packedGraphActions "+(d===4?"true":"false")+" i r (r.order+(if r.order < 21 then 1 else 0))";if(local.split(from).length!==2)throw Error("untouched actions "+d);local=local.replace(from,to);if(local.includes("r.neighborhoods")||local.includes("subsetRowFields 21")||!local.includes("private def fields (i : ℕ) : PackedRowFields :="))throw Error("unused neighborhood graph");return local};

const [originalPath, clusteredPath, manifestPath, dText, targetPath] = process.argv.slice(2);
const distance = Number(dText), manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
const expected = manifest.cases.find(record => record.distance === distance);
if (!targetPath || !expected) throw Error("expected original, clustered source, manifest, distance and output");
const original = readFileSync(originalPath, "utf8"), clustered = readFileSync(clusteredPath, "utf8");
const actual = auditPackedActions(original, distance);
for (const [key,value] of Object.entries(actual)) if (expected[key] !== value) throw Error("different " + key);
const source = render(clustered,distance), sha256 = createHash("sha256").update(source, "utf8").digest("hex");
if (sha256 !== expected.target_sha256 || Buffer.byteLength(source) !== expected.target_bytes) {
  throw Error("different packed finite proof source");
}
writeFileSync(targetPath,source,"utf8");
console.log(JSON.stringify({distance,sha256,...actual}));
