import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { findDeletion } from "./audit_vertex_deletions.mjs";
import { forcedClosure, terminalDeletion, saturatedAt, verifyReasons } from "./audit_capacity_trails.mjs";
import { materialize, physicalGuards, literalTable } from "./physical_deletion_case.mjs";

function population(bits){let n=0;for(let m=bits;m;m&=m-1)n++;return n;}

function adjacentHigh(host){
  for(let x=0;x<host.length;x++)if(population(host[x])>=4)
    for(let y=x+1;y<host.length;y++)if(((host[x]>>>y)&1) && population(host[y])>=4)return[x,y];
  throw Error("no adjacent high vertices");
}

function encodeProgram(host,rule) {
  if(rule.kind==="high") {
    const [x,y]=adjacentHigh(host);
    return 1n+4n*BigInt(x+32*y);
  }
  if(rule.kind.startsWith("delete")&&!rule.steps) {
    const t=terminalDeletion(host,rule.mask);
    return 2n+4n*(BigInt(t.cut)+(BigInt(t.marked)<<21n));
  }
  let data=0n;
  const h=host.slice(),steps=rule.steps;
  if(steps.length>7)throw Error("compact instruction count exceeded");
  for(const [i,[x,y]]of steps.entries()) {
    data|=BigInt(x+32*y)<<BigInt(10*i);
    h[x]|=1<<y;h[y]|=1<<x;
  }
  const shortage=rule.kind==="capacity";
  const t=shortage?{x:rule.x}:terminalDeletion(h,rule.mask);
  const terminal=shortage?BigInt(t.x):BigInt(t.cut)+(BigInt(t.marked)<<21n);
  data|=terminal<<BigInt(10*steps.length);
  return 1n+BigInt(shortage?2:3)+4n*(BigInt(steps.length)+8n*data);
}

/** Reconstruct the same reversed path search used in the lean BitParallelReach
 * decoder. Each returned path is checked separately as a simple edge sequence. */
export function automaticReasonsJS(host,x,marksOnly=false) {
  const n=host.length, layers=[1<<x];
  for(let j=0;j<(n<16?6:14);j++){
    let frontier=0;
    for(let v=0;v<n;v++)if(v!==x && (host[v]&layers[j]))frontier|=1<<v;
    layers.push(frontier);
  }
  function search(y,steps) {
    function seek(u,r,used,reversed){
      if(!r)return (host[u]>>>x)&1?[x,...reversed]:null;
      for(let choices=host[u]&layers[r]&~used;choices;choices&=choices-1){
        const bit=choices&-choices,v=31-Math.clz32(bit);
        const path=seek(v,r-1,used|bit,[v,...reversed]);
        if(path)return path;
      }
      return null;
    }
    return seek(y,steps,1<<y,[y]);
  }
  return host.map((_,y)=>{
    if(x===y)return "loop";
    if((host[x]>>>y)&1)return null;
    if(saturatedAt(host,y,marksOnly))return "saturated";
    return search(y,2) || search(y,6) || (n<16?null:search(y,14));
  });
}

function checkProgram(host,entry) {
  let raw=entry-1n;
  const type=Number(raw&3n);
  raw>>=2n;
  function checkDeletion(graph,data){
    const cut=Number(data&2097151n),marks=Number((data>>21n)&2097151n);
    if(data>>42n || terminalDeletion(graph,cut).marked!==marks)throw Error("wrong deletion field");
  }
  if(type===0){
    const x=Number(raw&31n),y=Number((raw>>5n)&31n);
    if(raw>>10n||x>=host.length||y>=host.length||!((host[x]>>>y)&1)||
       population(host[x])<4||population(host[y])<4)throw Error("invalid high edge");
    return "adjacent_high";
  }
  if(type===1){checkDeletion(host,raw);return "proper_deletion";}
  const graph=host.slice(),count=Number(raw&7n),fresh=21-host.length;
  raw>>=3n;
  for(let i=0;i<count;i++){
    const x=Number(raw&31n),y=Number((raw>>5n)&31n);
    raw>>=10n;
    if(x>=graph.length||y>=graph.length)throw Error("invalid forced labels");
    const possible=verifyReasons(graph,x,automaticReasonsJS(graph,x));
    if(!((possible>>>y)&1) || ((graph[x]>>>y)&1) || population(possible&~(1<<y))+fresh>=(x<2?2:3))
      throw Error("automatic decoder did not validate a forced edge");
    graph[x]|=1<<y;graph[y]|=1<<x;
  }
  if(type===2){
    const x=Number(raw&31n);
    if(raw>>5n||x>=graph.length || population(verifyReasons(graph,x,automaticReasonsJS(graph,x)))+fresh>=(x<2?2:3))
      throw Error("automatic decoder did not validate a terminal shortage");
  }else checkDeletion(graph,raw);
  return "degree_propagation";
}

export function tracePrograms(original,distance) {
  const edges=[],orders=[],branches=[],records=[];
  let neighbor=-1;
  const census=auditSubset(original,distance,{sharedLayers:true,
    onExtension(i,g,j){neighbor=j;branches[i]=(branches[i]??0)+1;},
    onState(i,n){orders[i]=n;},
    onReference(i,child,n,host){
      const initial=findDeletion(host,5), forced=initial??forcedClosure(host,15,210);
      if(!forced){(edges[i]??=[]).push([child,n]);return;}
      const code=encodeProgram(host,forced);
      (records[i]??=[]).push([neighbor,code]);
    }});
  const root=census.root,used=new Set([root]);
  for(let i=root;i>=0;i--){
    edges[i]??=[];
    if(used.has(i))for(const [child] of edges[i])used.add(child);
  }
  const rows=[...used].sort((x,y)=>x-y), masks=[],starts=[],programs=[],words=[];
  const kinds={high:0,deletion:0,propagation:0};
  for(const i of rows){
    starts.push(programs.length);let mask=0;
    for(const [j,code] of records[i]??[]){
      if((mask>>>j)&1)throw Error("duplicate program");
      mask|=1<<j;programs.push(code);words.push(programs.length);
      const tag=Number((code-1n)&3n);
      kinds[tag===0?"high":tag===1?"deletion":"propagation"]++;
    }
    masks.push(mask);
  }
  return {edges,orders,root,rows,masks,starts,programs,words,kinds,extensions:rows.reduce((v,i)=>v+branches[i],0)};
}

function capacityTables(trace) {
  const width=Math.max(1,...trace.programs.map(x=>x.toString(2).length));
  const plain=physicalGuards(trace), first=plain.indexOf("private def guardWordData"),
    end=plain.indexOf("private def before",first);
  if(first<0||end<=first)throw Error("missing capacity program bank");
  return (plain.slice(0,first)+literalTable("guardWord",trace.programs,width)+plain.slice(end))
    .replace("cuts (i j : ℕ) : ℕ × ℕ","programs (i j : ℕ) : ℕ")
    .replaceAll("then (0,0) else","then 0 else")
    .replace("let word := guardWord (firstGuard row + before neighbors j)\n      (word % 4194304,word / 4194304)","guardWord (firstGuard row + before neighbors j)");
}

export function materializeCapacity(original,explicit,distance) {
  const trace=tracePrograms(original,distance);
  const exclusionCheck=(i,j,host)=>{
    const mask=trace.masks[i];
    return ((mask>>>j)&1)?checkProgram(host,trace.programs[trace.starts[i]+population(mask&((1<<j)-1))]):null;
  };
  const output=materialize(original,explicit,distance,trace,{exclusionCheck,guardTable:capacityTables(trace)});
  const src=output.source.replace("import DeletionSearch","import CapacitySearch")
    .replaceAll("PhysicalDistance"+distance,"CapacityDistance"+distance)
    .replaceAll("deletionGuard cuts","capacityGuard programs 21")
    .replaceAll("deletion_search_conclude","capacity_search_conclude")
    .replaceAll("independent smaller cuts db","independent smaller programs db");
  if(/\b(cuts|deletionGuard|deletion_search_conclude)\b/.test(src) || !src.includes("capacity_search_conclude"))throw Error("incomplete graph-core replacement");
  return {source:src,evidence:output.evidence,program_count:trace.programs.length,maximum_bits:Math.max(0,...trace.programs.map(x=>x.toString(2).length))};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [, ,originalFile,explicitFile,manifestFile,dArg,destination]=process.argv;
  const d=Number(dArg),read=p=>readFileSync(p,"utf8"),digest=s=>createHash("sha256").update(s,"utf8").digest("hex");
  if(!Number.isInteger(d)||d<2||d>9||!destination)throw Error("expected pinned original, explicit, manifest, distance and destination");
  const original=read(originalFile),explicit=read(explicitFile),meta=JSON.parse(read(manifestFile));
  if(digest(original)!==meta.numerical_sources.find(x=>x.distance===d).original_sha256 ||
    digest(explicit)!==meta.targets.find(x=>x.distance===d).sha256)throw Error("input source pins differ");
  const output=materializeCapacity(original,explicit,d);
  writeFileSync(destination,output.source,"utf8");
  console.log(JSON.stringify({distance:d,source_bytes:Buffer.byteLength(output.source),source_sha256:digest(output.source),
    ...output.evidence,program_count:output.program_count,maximum_bits:output.maximum_bits}));
}
