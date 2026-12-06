import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { findDeletion } from "./audit_vertex_deletions.mjs";

export function forcedClosure(input,span=7,maxSteps=210,includeSplit=false) {
  const ht=input.slice(),n=ht.length,all=(1<<n)-1,fresh=21-n,steps=[];
  const size=bits=>{let s=0;for(let m=bits;m;m&=m-1)s++;return s;};
  for(let round=0;round<=maxSteps;round++) {
    if(round) {
      const terminal=findDeletion(ht,5);
      if(terminal)return {...terminal,steps};
    }
    const degree=ht.map(size);let high=0,saturated=0;
    for(let v=0;v<n;v++)if(degree[v]>=4)high|=1<<v;
    for(let v=0;v<n;v++)if(v<2&&degree[v]===2||degree[v]===3&&(ht[v]&(3|high)))saturated|=1<<v;
    let chosen=null,split=null;
    for(let x=0;x<n;x++) {
      const need=x<2?2:3;
      if(degree[x]+fresh>=need)continue;
      let two=0,three=0;
      for(let m=ht[x];m;m&=m-1)two|=ht[31-Math.clz32(m&-m)];
      two&=~(1<<x);
      for(let m=two;m;m&=m-1)three|=ht[31-Math.clz32(m&-m)];
      let open=all&~(ht[x]|(1<<x)|three|saturated);
      function walk(v,visited,r) {
        let next=ht[v]&~visited;
        if(r===1) {open&=~next;return;}
        while(next&&open){const b=next&-next;next^=b;walk(31-Math.clz32(b),visited|b,r-1);}
      }
      if(span>=7)walk(x,1<<x,7);
      if(span>=15 && n>=16)walk(x,1<<x,15);
      const available=degree[x]+fresh+size(open);
      if(available<need)return {kind:"capacity",steps,x,available};
      if(available===need && open && !chosen)chosen=[x,31-Math.clz32(open&-open)];
      if(includeSplit && available>need && open && (!split || size(open)<size(split.mask)))split={x,mask:open};
    }
    if(!chosen||round===maxSteps)return includeSplit && split?{kind:"undecided",steps,host:ht,split}:null;
    steps.push(chosen);
    const [x,y]=chosen;
    ht[x]|=1<<y;ht[y]|=1<<x;
  }
  throw Error("unreachable constraint search");
}

function bitCard(bits) {
  let count=0;
  for(let m=bits;m;m&=m-1)count++;
  return count;
}

export function saturatedAt(host,v,marksOnly=false) {
  const degree=host.map(bitCard);
  if(v<2 && degree[v]>=2)return true;
  return degree[v]>=3 && host.some((_,y)=>((host[v]>>>y)&1) && (y<2 || (!marksOnly && degree[y]>=4)));
}

/** For each impossible named neighbor, either retain the saturation proof or
 * a list of distinct vertices which would form a 4, 8 or 16-cycle. */
function explainNeighbors(host,x,span) {
  const n=host.length, why=Array(n).fill(null), all=(1<<n)-1;
  let unknown=all&~host[x]&~(1<<x);
  why[x]="loop";
  for(let v=0;v<n;v++)if(((unknown>>>v)&1) && saturatedAt(host,v)) {
    why[v]="saturated";unknown&=~(1<<v);
  }
  const path=[x];
  function search(v,seen,length) {
    if(!unknown)return;
    if(length===0) {
      if((unknown>>>v)&1){why[v]=path.slice();unknown&=~(1<<v);}
      return;
    }
    for(let next=host[v]&~seen;next&&unknown;next&=next-1){
      const b=next&-next,y=31-Math.clz32(b);
      path.push(y);search(y,seen|b,length-1);path.pop();
    }
  }
  for(const length of [3,7,15])if(length<=span && length<n)search(x,1<<x,length);
  return why;
}

export function verifyReasons(host,x,why,marksOnly=false) {
  const n=host.length;
  if(why.length!==n || x<0 || x>=n)throw Error("incomplete neighbor explanation");
  let allowed=0;
  for(let y=0;y<n;y++) {
    const w=why[y];
    if(w===null){allowed|=1<<y;continue;}
    if(w==="loop") {if(x!==y)throw Error("spurious loop");}
    else if(w==="saturated") {
      if((host[x]>>>y)&1 || !saturatedAt(host,y,marksOnly))throw Error("spurious saturated nonedge");
    } else {
      if(![4,8,16].includes(w.length)||w[0]!==x||w.at(-1)!==y||new Set(w).size!==w.length||
         w.some(v=>!Number.isInteger(v)||v<0||v>=n) ||
         w.slice(1).some((v,k)=>!((host[w[k]]>>>v)&1)))throw Error("invalid ring witness");
    }
  }
  return allowed;
}

export function terminalDeletion(host,cut) {
  const n=host.length,all=(1<<n)-1;
  if(cut<=0||cut>=all)throw Error("non-proper terminal deletion");
  let marked=0;
  for(let x=0;x<n;x++){
    const degree=bitCard(host[x]);
    if((cut>>>x)&1){
      if(!saturatedAt(host,x))throw Error("terminal deletion includes non-saturated vertex");
    }else{
      const remaining=Math.max(x<2?2:3,degree)-bitCard(host[x]&cut);
      if(remaining<2)throw Error("invalid terminal residual degree");
      if(remaining===2)marked|=1<<x;
    }
  }
  if(bitCard(marked)>2)throw Error("terminal deletion has too many marks");
  return {kind:"deletion",cut,marked};
}

export function detailedTrail(input,closure,span) {
  const host=input.slice(),n=input.length,steps=[];
  for(const [x,y] of closure.steps) {
    const why=explainNeighbors(host,x,span), possible=verifyReasons(host,x,why);
    if(!((possible>>>y)&1) || (host[x]>>>y)&1 || bitCard(possible&~(1<<y))+21-n >= (x<2?2:3))
      throw Error("the named edge is not forced");
    steps.push({x,y,why});
    host[x]|=1<<y;host[y]|=1<<x;
  }
  if(closure.kind==="capacity"){
    const x=closure.x,why=explainNeighbors(host,x,span),possible=verifyReasons(host,x,why);
    if(bitCard(possible)+21-n >= (x<2?2:3))throw Error("missing terminal shortage");
    return {steps,last:{kind:"shortage",x,why}};
  }
  if(closure.kind.startsWith("delete"))return {steps,last:terminalDeletion(host,closure.mask)};
  throw Error("complete witness unavailable for "+closure.kind);
}


export function auditPropagation(original,distance,span,digest) {
  const edges=[], branches=[], offers=[];
  let neighbor=-1;
  const audit=auditSubset(original,distance,{sharedLayers:true,
    onExtension(i,host,j){neighbor=j;branches[i]=(branches[i]??0)+1;},
    onReference(i,child,n,host){
      if(findDeletion(host,5))return;
      const closure=forcedClosure(host,span,210);
      if(!closure){(edges[i]??=[]).push(child);return;}
      (offers[i]??=[]).push(neighbor);
    }
  });
  const reached=new Set([audit.root]);
  for(let i=audit.root;i>=0;i--)if(reached.has(i))for(const child of (edges[i]??[]))reached.add(child);
  const sums={forced:0,shortage:0,deletion:0,loop:0,saturated:0,ring4:0,ring8:0,ring16:0};
  const examples={},leafHashes=[];
  const histogram={};
  let checked=0;
  function countReasons(why) {
    for(const witness of why)if(witness!==null){
      const key=typeof witness==="string"?witness:"ring"+witness.length;
      if(!(key in sums))throw Error("unknown proof term");
      sums[key]++;
    }
  }
  auditSubset(original,distance,{sharedLayers:true,
    onExtension(i,host,j){neighbor=j;},
    onReference(i,child,n,host){
      if(!reached.has(i) || !(offers[i]??[]).includes(neighbor))return;
      const closure=forcedClosure(host,span,210), trail=detailedTrail(host,closure,span);
      checked++;sums[trail.last.kind]++;sums.forced+=trail.steps.length;
      histogram[trail.steps.length]=(histogram[trail.steps.length]??0)+1;
      for(const step of trail.steps)countReasons(step.why);
      if(trail.last.why)countReasons(trail.last.why);
      const row={i,j:neighbor,child,n,graph:host,trail};
      const key=trail.last.kind+"_"+trail.steps.length;
      examples[key]??=row;
      leafHashes.push(digest(JSON.stringify(row)));
    }
  });
  if(checked!==[...reached].reduce((n,i)=>n+(offers[i]??[]).length,0))throw Error("incomplete certificate replay");
  return {distance,span,rows:reached.size,extensions:[...reached].reduce((n,i)=>n+branches[i],0),
    checked,counts:sums,forced_step_histogram:histogram,ordered_witness_sha256:digest(leafHashes.join("\n")+"\n"),examples};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [, ,file,darg,sarg,destination]=process.argv;
  const distance=Number(darg),span=Number(sarg);
  if(!Number.isInteger(distance)||distance<2||distance>9||![7,15].includes(span)||!destination)
    throw Error("expected original Lean file, distance, maximum odd path length and output");
  const original=readFileSync(file,"utf8");
  const digest=data=>createHash("sha256").update(data,"utf8").digest("hex");
  const result=auditPropagation(original,distance,span,digest);
  writeFileSync(destination,JSON.stringify({original_sha256:digest(original),...result},null,2)+"\n","utf8");
  const {examples,...summary}=result;
  console.log(JSON.stringify(summary));
}
