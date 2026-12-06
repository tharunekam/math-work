import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { auditLean } from "./audit_saturated_source.mjs";
import { traceDeletion, renderDeletion } from "./render_deletion_case.mjs";

const mask = width => (1n << BigInt(width)) - 1n;
const bitLength = value => value === 0n ? 0 : value.toString(2).length;

function gamma(value) {
  const top=BigInt(value+1), n=bitLength(top)-1;
  return [BigInt(1)<<BigInt(n) | (top-(1n<<BigInt(n)))<<BigInt(n+1),2*n+1];
}

function concatenate(fields) {
  let data=0n, size=0;
  for(const [value,width] of fields) {
    if(!Number.isSafeInteger(width) || width<0 || value<0n || value>mask(width))throw Error("invalid bit interval");
    data |= value << BigInt(size);
    size += width;
  }
  return [data,size];
}

function geometry(row, basis) {
  const {n,pivot,seen,graph}=row, width=n*(n-1)/2;
  const diff=(basis & mask(width)) ^ graph;
  const changes=[];
  for(let i=0;i<width;i++)if((diff>>BigInt(i))&1n)changes.push(i);
  const neighbors=Array.from({length:n},()=>[]);
  for(let v=1,i=0;v<n;v++)for(let u=0;u<v;u++,i++)if((graph>>BigInt(i))&1n){
    neighbors[u].push(v);
    neighbors[v].push(u);
  }
  const eligible=Array.from({length:n},(_,v)=>v).filter(v=>neighbors[v].length<(v<2?2:3));
  const index=eligible.indexOf(pivot);
  if(index<0)throw Error("pivot is saturated");
  const slots=pivot<2?0:2-neighbors[pivot].length;
  const extras=seen.filter(v=>!neighbors[pivot].includes(v));
  if(extras.length>slots || !neighbors[pivot].every(v=>seen.includes(v)))throw Error("bad exclusions");
  while(extras.length<slots)extras.push(31);
  return [[1n<<BigInt(21-n),22-n],gamma(changes.length),
    ...changes.map(p=>[BigInt(p),8]),[BigInt(index),bitLength(BigInt(eligible.length-1))],
    ...extras.map(v=>[BigInt(v),5])];
}

function changedReferences(row,oldIndex,newIndex,inverse,guardMask) {
  const fields=[],old=row.residual;
  let cursor=0;
  const slice=(a,b)=>(old>>BigInt(a))&mask(b-a);
  for(const [neighbor,child,start,end] of row.references) {
    if(start<cursor || end<=start || end>row.length)throw Error("overlapping child fields");
    fields.push([slice(cursor,start),start-cursor]);
    const [original,width]=gamma(oldIndex-1-child);
    if(end-start!==width || slice(start,end)!==original)throw Error("original child bits differ");
    const cut=(guardMask>>>neighbor)&1;
    if(!cut && !(0<=inverse[child] && inverse[child]<newIndex))throw Error("retained edge is not backward");
    fields.push(gamma(cut?0:newIndex-1-inverse[child]));
    cursor=end;
  }
  fields.push([slice(cursor,row.length),row.length-cursor]);
  return concatenate(fields);
}

function getRows(original,distance,cap=21) {
  const data=[];
  auditSubset(original,distance,{sharedLayers:true,
    onRowInput(i,row) {data[i]={...row,references:[]};},
    onNeighborStart(i,j,start) {if(cap<21 && j===cap && data[i].n===cap)data[i].stopAt=start;},
    onReferenceCode(i,j,child,start,end) {if(j<cap)data[i].references.push([j,child,start,end]);},
    onResidualEnd(i,end) {data[i].length=data[i].stopAt??end;}
  });
  return data;
}

/** Independently recompute all graph masks, pivot exclusions and relative child addresses. */
export function physicalRows(original,distance,trace) {
  const old=getRows(original,distance,trace.bound??21), active=trace.rows;
  const inverse=Array(old.length).fill(-1);
  active.forEach((i,j)=>inverse[i]=j);
  const words=[],bases=[];
  for(let start=0;start<active.length;start+=32) {
    const indexes=active.slice(start,start+32),rows=indexes.map(i=>old[i]);
    let basis=0n;
    for(let edge=0;edge<210;edge++) {
      const fitting=rows.filter(r=>edge<r.n*(r.n-1)/2);
      if(fitting.filter(r=>(r.graph>>BigInt(edge))&1n).length*2>fitting.length)basis|=1n<<BigInt(edge);
    }
    bases.push(basis);
    rows.forEach((row,j)=>{
      const index=start+j,oldIndex=indexes[j];
      const payload=changedReferences(row,oldIndex,index,inverse,trace.masks[index]);
      words.push(concatenate([...geometry(row,basis),payload]));
    });
  }
  return {words,bases};
}

function countBits(value) {
  let count=0;
  for(let m=value;m;m&=m-1)count++;
  return count;
}

/** Check the conditions appearing in highEdgeOK and deletionOK directly on the
 * augmented graph. A missing advice entry leaves the original witness intact. */
function checkHint(trace,row,neighbor,host) {
  const presence=trace.masks[row];
  if(!((presence>>>neighbor)&1))return null;
  const word=trace.words[trace.starts[row]+countBits(presence&((1<<neighbor)-1))];
  const tag=word%2**22, extra=Math.floor(word/2**22);
  const n=host.length, degree=host.map(countBits);
  if(tag===1) {
    const x=extra%32, y=Math.floor(extra/32);
    if(x>=n || y>=n || !((host[x]>>>y)&1) || degree[x]<4 || degree[y]<4)throw Error("invalid high pair");
    return "adjacent_high";
  }
  const cut=tag-2, marked=extra, universe=(1<<n)-1;
  if(cut<=0 || cut>=universe || (marked&~universe)!==0 || countBits(marked)>2)throw Error("invalid retained set");
  for(let x=0;x<n;x++) {
    if((cut>>>x)&1) {
      const known=(x<2 && degree[x]>=2) || (degree[x]>=3 &&
        host.some((_,y)=>((host[x]>>>y)&1) && (y<2 || degree[y]>=4)));
      if(!known)throw Error("cut vertex not certified saturated");
    } else {
      const required=(marked>>>x)&1?2:3;
      if(required+countBits(host[x]&cut)>Math.max(x<2?2:3,degree[x]))throw Error("degree budget exceeded");
    }
  }
  return "proper_deletion";
}

export function readPhysical(word,basis) {
  let [bits,width]=word;
  const take=k=>{if(k<0||k>width)throw Error("truncated physical word");const v=bits&mask(k);bits>>=BigInt(k);width-=k;return v;};
  const unary=()=>{let k=0;while(take(1)===0n)k++;return k;};
  const n=21-unary(),log=unary(),count=Number((1n<<BigInt(log))+take(log)-1n);
  const widthGraph=n*(n-1)/2;
  let graph=basis&mask(widthGraph),previous=-1;
  for(let k=0;k<count;k++) {
    const edge=Number(take(8));if(edge<=previous||edge>=widthGraph)throw Error("incorrect residual graph position");
    graph^=1n<<BigInt(edge);previous=edge;
  }
  const neighbors=Array.from({length:n},()=>[]);
  for(let i=1,pos=0;i<n;i++)for(let j=0;j<i;j++,pos++)if((graph>>BigInt(pos))&1n){neighbors[i].push(j);neighbors[j].push(i);}
  const eligible=neighbors.flatMap((xs,i)=>xs.length<(i<2?2:3)?[i]:[]);
  if(!eligible.length)throw Error("no eligible pivot");
  const pivot=eligible[Number(take(bitLength(BigInt(eligible.length-1))))];
  if(pivot===undefined)throw Error("pivot out of bounds");
  const seen=new Set(neighbors[pivot]);
  for(let k=0;k<(pivot<2?0:2-neighbors[pivot].length);k++) {
    const v=Number(take(5));if(v<n)seen.add(v);else if(v!==31)throw Error("invalid empty exclusion");
  }
  return {n,pivot,graph,seen:[...seen].sort((a,b)=>a-b),remaining:bits};
}

export function expandedEncoding(row) {
  const {n,pivot,seen,graph,remaining}=row;
  let bits=BigInt(n | pivot<<5 | seen.length<<10);
  seen.forEach((v,i)=>bits|=BigInt(v)<<BigInt(12+5*i));
  const skip=13+5*seen.length;
  bits |= graph<<BigInt(skip);
  bits |= remaining<<BigInt(skip+n*(n-1)/2);
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let text="";
  while(bits){text=alphabet[Number(bits&63n)]+text;bits>>=6n;}
  return text||"A";
}

export function auditPhysical(original,distance,trace,physical,exclusionCheck) {
  const {words,bases}=physical;
  const old=getRows(original,distance,trace.bound??21);
  const banks=[];
  for(let i=0;i<words.length;i++) {
    const group=Math.floor(i/32), r=readPhysical(words[i],bases[group]);
    const expected=old[trace.rows[i]];
    if(r.n!==expected.n || r.pivot!==expected.pivot || r.graph!==expected.graph ||
       JSON.stringify(r.seen)!==JSON.stringify(expected.seen))throw Error("projected named graph changed");
    (banks[group]??=[]).push(expandedEncoding(r));
  }
  const total=words.length;
  const probe="namespace Erdos64BoundedCycles.LocalDistance"+distance+"\n"+
    "private def bases : Array ℕ := #["+bases.map(b=>"0x"+b.toString(16)).join(",")+"]\n"+
    "local_search_conclude (total := "+total+") (root := "+(total-1)+")\n"+
    "near db witness ["+Array.from({length:distance+1},(_,v)=>v).join(",")+"]\n";
  const result=auditLean(probe,{banks,ambientCap:trace.bound??21,rankless:true,automatic:distance===4,sharedLayers:true,
    checkDeletionHint:exclusionCheck ? ((i,j,host)=>exclusionCheck(i,j,host,old[trace.rows[i]])) :
      ((i,j,host)=>checkHint(trace,i,j,host))});
  if(result.rows!==total || result.branch_witnesses!==trace.extensions ||
    (result.witnesses.adjacent_high??0)!==trace.kinds.high ||
    (result.witnesses.proper_deletion??0)!==trace.kinds.deletion ||
    (result.witnesses.degree_propagation??0)!==(trace.kinds.propagation??0))throw Error("physical witness census changed");
  return {rows:result.rows,extensions:result.branch_witnesses,witnesses:result.witnesses};
}

export function literalTable(name,values,width) {
  const [data]=concatenate(values.map(v=>[BigInt(v),width]));
  return "private def "+name+"Data : ℕ := 0x"+data.toString(16)+"\n\n"+
    "private def "+name+" (i : ℕ) : ℕ :=\n  ("+name+"Data >>> ("+width+"*i)) &&& "+mask(width)+"\n\n";
}

function physicalTables(words,bases) {
  const blocks=[];
  for(let i=0;i<words.length;i+=16) {
    const part=words.slice(i,i+16);
    const w=Math.max(1,...part.map(x=>bitLength(BigInt(x[1]))));
    const [size]=concatenate([[BigInt(w),4],...part.map(x=>[BigInt(x[1]),w])]);
    const packed=concatenate(part)[0];
    blocks.push([size,packed]);
  }
  const widthSize=Math.max(...blocks.map(x=>bitLength(x[0])));
  const offsets=[0],pieces=[];
  for(const [,packed]of blocks){
    const width=Math.max(1,bitLength(packed));offsets.push(offsets.at(-1)+width);pieces.push([packed,width]);
  }
  const raw=concatenate(pieces)[0],widthOffset=bitLength(BigInt(offsets.at(-1)));
  const widths=literalTable("blockLength",blocks.map(x=>x[0]),widthSize);
  const starts=literalTable("blockStart",offsets,widthOffset);
  const graphBases=literalTable("base",bases,Math.max(1,...bases.map(bitLength)));
  const bank="private def blockData : ℕ := 0x"+raw.toString(16)+"\n\n"+
     "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n"+
     "  let first := blockStart i\n  let past := blockStart (i+1)\n"+
     "  (blockLength i,(blockData >>> first) % (2^(past-first)))\n\n";
  for(let i=0;i<blocks.length;i++) {
    if(((raw>>BigInt(offsets[i]))&mask(offsets[i+1]-offsets[i]))!==blocks[i][1])throw Error("physical packing mismatch");
  }
  return widths+starts+bank+graphBases;
}

export function physicalGuards(trace) {
  const groups=[],starts=[],masks=[],wordStarts=[];
  for(let i=0;i<trace.masks.length;i+=32) {
    let presence=0n;starts.push(masks.length);
    trace.masks.slice(i,i+32).forEach((v,k)=>{
      if(v) {presence|=1n<<BigInt(k);masks.push(v);wordStarts.push(trace.starts[i+k]);}
    });
    groups.push(presence);
  }
  for(let i=0;i<trace.masks.length;i++) {
    const group=Math.floor(i/32),slot=i%32,present=groups[group];
    const ix=starts[group]+countBits(Number(present&mask(slot)));
    if(((present>>BigInt(slot))&1n)!==0n) {
      if(masks[ix]!==trace.masks[i]||wordStarts[ix]!==trace.starts[i])throw Error("sparse guard relocation failed");
    } else if(trace.masks[i]!==0)throw Error("lost row guard");
  }
  const width=x=>Math.max(1,bitLength(BigInt(x)));
  return literalTable("groupPresence",groups,32)+literalTable("firstGuardRow",starts,width(masks.length))+
    literalTable("guardPresence",masks,21)+literalTable("firstGuard",wordStarts,width(trace.words.length))+
    literalTable("guardWord",trace.words,43)+
    "private def before : ℕ → ℕ → ℕ\n  | _,0 => 0\n"+
    "  | m,k+1 => before m k + (if m.testBit k then 1 else 0)\n\n"+
    "private def cuts (i j : ℕ) : ℕ × ℕ :=\n"+
    "  let group := i/32\n  let offset := i%32\n  let rows := groupPresence group\n"+
    "  if !rows.testBit offset then (0,0) else\n"+
    "    let row := firstGuardRow group + before rows offset\n    let neighbors := guardPresence row\n"+
    "    if !neighbors.testBit j then (0,0) else\n"+
    "      let word := guardWord (firstGuard row + before neighbors j)\n"+
    "      (word % 4194304,word / 4194304)\n\n";
}

export function materialize(original,explicit,distance,trace,options={}) {
  const c=renderDeletion(explicit,distance,trace), physical=physicalRows(original,distance,trace);
  const evidence=auditPhysical(original,distance,trace,physical,options.exclusionCheck);
  let source=c.source;
  function replaceBetween(first,last,replacement) {
    const start=source.indexOf(first),end=source.indexOf(last,start+first.length);
    if(start<0||end<=start||source.indexOf(first,start+1)!==-1)throw Error("missing physical source boundary: "+first);
    source=source.slice(0,start)+replacement+source.slice(end);
  }
  replaceBetween("private def blockSizes","private def fields",physicalTables(physical.words,physical.bases));
  source=source.replace("  let i := originalIndex i\n","");
  const cap=trace.bound??21;
  const decoder=distance===4?"sharedAutomaticActions":"sharedRanklessActions";
  const old="("+decoder+" (originalIndex i) r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < "+cap+" then 1 else 0)) r.residual).map (fun entry => (remap entry.1, entry.2))";
  if(source.split(old).length!==2)throw Error("missing original row address");
  source=source.replace(old,decoder+" i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < "+cap+" then 1 else 0)) r.residual");
  replaceBetween("private def guardMaskData","private def guard (",options.guardTable ?? physicalGuards(trace));
  source=source.replaceAll("DeletionDistance"+distance,"PhysicalDistance"+distance);
  if(source.includes("originalIndex")||source.includes("targetIndex")||source.includes("remap"))throw Error("old addressing survived");
  return {source,evidence};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [, , originalFile,explicitFile,manifestFile,dArg,destination]=process.argv;
  const d=Number(dArg);
  if(!Number.isInteger(d)||d<2||d>9||!destination)throw Error("expected original, explicit, manifest, distance and output");
  const read=p=>readFileSync(p,"utf8"),digest=s=>createHash("sha256").update(s,"utf8").digest("hex");
  const original=read(originalFile),explicit=read(explicitFile),meta=JSON.parse(read(manifestFile));
  if(digest(original)!==meta.numerical_sources.find(x=>x.distance===d).original_sha256 ||
    digest(explicit)!==meta.targets.find(x=>x.distance===d).sha256)throw Error("exact source pin mismatch");
  const trace=traceDeletion(original,d),output=materialize(original,explicit,d,trace);
  writeFileSync(destination,output.source,"utf8");
  console.log(JSON.stringify({distance:d,source_sha256:digest(output.source),bytes:Buffer.byteLength(output.source),
    ...output.evidence}));
}
