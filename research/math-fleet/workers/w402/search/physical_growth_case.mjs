import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { findDeletion } from "./audit_vertex_deletions.mjs";
import { verifyReasons, terminalDeletion } from "./audit_capacity_trails.mjs";
import { automaticReasonsJS } from "./physical_capacity_case.mjs";
import { materialize, physicalGuards, literalTable } from "./physical_deletion_case.mjs";

function freshOrSplit(input,span=7,maxSteps=210,bound=21,deletionLimit=5,marksOnly=false) {
  const ht=input.slice(),steps=[];
  const size=bits=>{let s=0;for(let m=bits;m;m&=m-1)s++;return s;};
  for(let round=0;round<=maxSteps;round++) {
    if(round && !marksOnly) {
      const terminal=findDeletion(ht,deletionLimit);
      if(terminal)return {...terminal,steps};
    }
    const n=ht.length,all=(1<<n)-1,fresh=bound-n;
    const degree=ht.map(size);let high=0,saturated=0;
    if(!marksOnly)for(let v=0;v<n;v++)if(degree[v]>=4)high|=1<<v;
    for(let v=0;v<n;v++)if(v<2&&degree[v]===2||degree[v]===3&&(ht[v]&(3|high)))saturated|=1<<v;
    let chosen=null, split=null;
    for(let x=0;x<n;x++) {
      const need=x<2?2:3;
      if(degree[x]>=need)continue;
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
      if(degree[x]+size(open)<need && fresh>0 && !chosen)chosen=[x,n];
      const includeFresh=fresh>0 && degree[x]+fresh>=need;
      const count=size(open)+Number(includeFresh);
      if(available>need && count>0 && (!split || count<split.count))split={x,mask:open,includeFresh,count};
    }
    if(!chosen||round===maxSteps)return split?{kind:'undecided',host:ht,steps,split}:null;
    steps.push(chosen);
    const [x,y]=chosen;
    if(y===n)ht.push(0);
    ht[x]|=1<<y;ht[y]|=1<<x;
  }
  throw Error("unreachable constraint search");
}

function freshSplit(host,span,depth,width,bound,deletionLimit,marksOnly) {
  const cut=marksOnly?null:findDeletion(host,deletionLimit);
  if(cut)return {...cut,steps:[]};
  const proof=freshOrSplit(host,span,210,bound,deletionLimit,marksOnly);
  if(!proof||proof.kind!=="undecided")return proof;
  if(!depth)return null;
  const {x,mask}=proof.split;
  if(proof.split.count>width)return null;
  const branches=[];
  for(let m=mask;m;m&=m-1) {
    const y=31-Math.clz32(m&-m), g=proof.host.slice();
    g[x]|=1<<y;g[y]|=1<<x;
    const result=freshSplit(g,span,depth-1,width,bound,deletionLimit,marksOnly);
    if(!result)return null;
    branches.push([y,result]);
  }
  if(proof.split.includeFresh) {
    const g=proof.host.slice(), y=g.length;
    g.push(1<<x);g[x]|=1<<y;
    const result=freshSplit(g,span,depth-1,width,bound,deletionLimit,marksOnly);
    if(!result)return null;
    branches.push([y,result]);
  }
  return {kind:proof.split.includeFresh?"freshSplit":"split",steps:proof.steps,x,branches};
}

function cardinal(bits) {
  let k=0;
  for(let v=bits;v;v&=v-1)k++;
  return k;
}

function addNamedEdge(host,x,y) {
  const out=host.slice();
  if(y===out.length)out.push(0);
  if(x<0||x>=host.length||x===y||y<0||y>=out.length||out.length>21 || ((out[x]>>>y)&1))throw Error("invalid tree edge");
  out[x]|=1<<y;out[y]|=1<<x;return out;
}

function compileGrowth(host,rule,intern) {
  const n=host.length;
  let g=host,steps=[];
  for(const [x,y] of rule.steps??[]) {
    steps.push([x,y,g.length]);
    g=addNamedEdge(g,x,y);
  }
  let index;
  if(rule.kind==="high") {
    let found=false;
    for(let x=0;x<g.length&&!found;x++)if(cardinal(g[x])>=4)
      for(let y=x+1;y<g.length;y++)if(((g[x]>>>y)&1) && cardinal(g[y])>=4) {
        index=intern([0,x,y]);found=true;break;
      }
    if(!found)throw Error("missing high edge");
  }else if(rule.kind.startsWith("delete")) {
    const t=terminalDeletion(g,rule.mask);index=intern([1,t.cut,t.marked]);
  }else if(rule.kind==="capacity")index=intern([2,rule.x]);
  else if(rule.kind==="split" || rule.kind==="freshSplit") {
    const {x}=rule, branches=rule.branches.map(([y,child])=>[y,compileGrowth(addNamedEdge(g,x,y),child,intern)]);
    index=intern([rule.kind==="split"?5:6,x,branches]);
  }else throw Error("unknown growth termination");
  for(let i=steps.length-1;i>=0;i--) {
    const [x,y,n0]=steps[i];
    index=intern(y===n0?[4,x,index]:[3,x,y,index]);
  }
  return index;
}

function successors(row) {
  if(row[0]===3)return[row[3]];
  if(row[0]===4)return[row[2]];
  if(row[0]===5||row[0]===6)return row[2].map(t=>t[1]);
  return [];
}

function encodeGrowth(row,remap) {
  const [tag,x,y,z]=row;
  let data;
  if(tag===0)data=BigInt(x+32*y);
  else if(tag===1)data=BigInt(x)+(BigInt(y)<<21n);
  else if(tag===2)data=BigInt(x);
  else if(tag===3)data=BigInt(x+32*y)+(BigInt(remap[z])<<10n);
  else if(tag===4)data=BigInt(x)+(BigInt(remap[y])<<5n);
  else {
    let presence=0,refs=0n,position=0,previous=-1;
    for(const [v,ref] of y) {
      if(v<0||v>21||v<=previous || ((presence>>>v)&1) || !remap[ref] || remap[ref]>=2**20)throw Error("invalid sparse growth children");
      previous=v;presence|=1<<v;refs|= BigInt(remap[ref]) << BigInt(20*position++);
    }
    data=BigInt(x)+(BigInt(presence)<<5n)+(refs<<27n);
  }
  return BigInt(tag)+8n*data;
}

export function traceGrowth(original,distance,depth=3,width=4,bound=21,deletionLimit=5,marksOnly=false) {
  const edges=[],orders=[],branches=[],records=[], all=[null], index=new Map();
  const intern=row=>{const key=JSON.stringify(row);let id=index.get(key);if(!id){id=all.length;index.set(key,id);all.push(row);}return id;};
  let neighbor=-1;
  const census=auditSubset(original,distance,{sharedLayers:true,
    onExtension(i,g,j){neighbor=j;if(g.length<=bound)branches[i]=(branches[i]??0)+1;},
    onState(i,n){orders[i]=n;},
    onReference(i,child,n,host){
      if(n>bound)return;
      const advice=freshSplit(host,15,depth,width,bound,deletionLimit,marksOnly);
      if(!advice){(edges[i]??=[]).push([child,n]);return;}
      const idx=compileGrowth(host,advice,intern);
      (records[i]??=[]).push([neighbor,idx]);
    }});
  const root=census.root,used=new Set([root]);
  for(let i=root;i>=0;i--){edges[i]??=[];if(used.has(i))for(const [child] of edges[i])used.add(child);}
  const rows=[...used].sort((a,b)=>a-b),active=new Set();
  for(const i of rows)for(const [,id] of records[i]??[])active.add(id);
  for(let id=all.length-1;id>0;id--)if(active.has(id))for(const sub of successors(all[id])) {
    if(sub<=0||sub>=id)throw Error("growth program is not a backward DAG");active.add(sub);
  }
  const roots=[...active].sort((a,b)=>a-b),remap=Array(all.length).fill(0),bank=[7n],heights=[0],tags=Array(7).fill(0);
  roots.forEach((old,j)=>{remap[old]=j+1;const row=all[old],deps=successors(row);tags[row[0]]++;
    bank.push(encodeGrowth(row,remap));heights.push(1+Math.max(0,...deps.map(v=>heights[remap[v]])));});
  const masks=[],starts=[],words=[],kinds={high:0,deletion:0,propagation:0};
  for(const i of rows){starts.push(words.length);let mask=0;
    for(const [j,id] of records[i]??[]){
      if((mask>>>j)&1)throw Error("duplicate physical exclusion");mask|=1<<j;
      words.push(remap[id]);const tag=all[id][0];kinds[tag===0?"high":tag===1?"deletion":"propagation"]++;
    }masks.push(mask);
  }
  return {root,rows,edges,orders,masks,starts,words,bank,kinds,tags,depth,width,bound,
    fuel:Math.max(...heights),extensions:rows.reduce((v,i)=>v+branches[i],0)};
}

function insertMatrixEdge(matrix,x,y) {
  return matrix | (1n << BigInt(22*x+y)) | (1n << BigInt(22*y+x));
}

function triangleMatrix(triangle,n) {
  let matrix=0n;
  for(let x=1;x<n;x++)for(let y=0;y<x;y++)if((triangle>>BigInt(x*(x-1)/2+y))&1n) {
    matrix=insertMatrixEdge(matrix,x,y);
  }
  return matrix;
}

function matrixAddress(instruction,matrix) {
  if(instruction<0||instruction>=1048576)throw Error("instruction outside the twenty-bit address field");
  return (matrix<<20n)|BigInt(instruction);
}

function assertMatrixAddress(host,entry,address) {
  if(Number(address&1048575n)!==entry)throw Error("matrix address changed the instruction");
  let rest=address>>20n;
  for(const row of host){
    if(Number(rest&4194303n)!==row)throw Error("incremental matrix differs from the independently rebuilt graph");
    rest>>=22n;
  }
  if(rest)throw Error("matrix contains phantom vertices");
}

export function validateGrowth(bank,host,entry,fuel,counts,bound,address=null,marksOnly=false) {
  if(address!==null)assertMatrixAddress(host,entry,address);
  const next=(x,y,child)=>address===null?null:matrixAddress(child,insertMatrixEdge(address>>20n,x,y));
  const n=host.length;
  if(fuel<=0||!entry||entry>=bank.length)throw Error("unresolved advice");
  const word=bank[entry],tag=Number(word&7n),r=word>>3n;
  if(marksOnly && tag<2)throw Error("edge minimization rule in a marked-shell tree");
  counts[tag]++;
  const x=Number(r&31n), y=Number((r>>5n)&31n);
  if(tag===0){if(x>=n||y>=n||!((host[x]>>>y)&1)||cardinal(host[x])<4||cardinal(host[y])<4)throw Error("invalid high edge");return "adjacent_high";}
  if(tag===1){if(r>>42n||terminalDeletion(host,Number(r&2097151n)).marked!==Number(r>>21n))throw Error("invalid deletion");return "proper_deletion";}
  if(x>=n)throw Error("invalid pivot");
  const possible=verifyReasons(host,x,automaticReasonsJS(host,x,marksOnly),marksOnly),required=x<2?2:3,named=cardinal(possible),fresh=bound-n;
  if(tag===2){if(named+fresh>=required)throw Error("unproven capacity shortage");}
  else if(tag===3){
    if(y>=n||cardinal(possible&~(1<<y))+fresh>=required)throw Error("unproven forced neighbor");
    validateGrowth(bank,addNamedEdge(host,x,y),Number(r>>10n),fuel-1,counts,bound,next(x,y,Number(r>>10n)),marksOnly);
  }else if(tag===4){
    if(!fresh||named>=required)throw Error("unproven fresh neighbor");
    validateGrowth(bank,addNamedEdge(host,x,n),Number(r>>5n),fuel-1,counts,bound,next(x,n,Number(r>>5n)),marksOnly);
  }else if(tag===5||tag===6){
    const needFresh=tag===6 && fresh>0;
    if(cardinal(host[x])+(tag===5?fresh:0)>=required)throw Error("false partition premise");
    const missing=(possible&~host[x])|(needFresh?(1<<n):0);
    const presence=Number((r>>5n)&4194303n);
    if(missing!==presence)throw Error("branch omits an admissible neighbor");
    let refs=r>>27n;
    for(let m=missing;m;m&=m-1){const y=31-Math.clz32(m&-m);
      validateGrowth(bank,addNamedEdge(host,x,y),Number(refs&1048575n),fuel-1,counts,bound,next(x,y,Number(refs&1048575n)),marksOnly);refs>>=20n;}
    if(refs)throw Error("trailing child address");
  }else throw Error("invalid opcode");
  return "degree_propagation";
}


/** Keep the compact advice addresses within proof trees and physically group
 * instructions by opcode and arity. The Lean decoder receives the same
 * instruction layout (20 bits per child), reconstructed from the local width. */
function groupGrowthBank(trace) {
  const old=trace.bank,root=trace.words;
  const groups=new Map();
  const parse=word=>{
    const tag=Number(word&7n),data=word>>3n,x=Number(data&31n);
    if(tag<3)return {tag,data,refs:[]};
    if(tag===3)return {tag,head:data&1023n,bits:10,refs:[Number(data>>10n)]};
    if(tag===4)return {tag,head:data&31n,bits:5,refs:[Number(data>>5n)]};
    if(tag!==5&&tag!==6)throw Error("invalid growth opcode");
    const presence=Number((data>>5n)&4194303n);
    let stream=data>>27n;
    const refs=[];
    for(let m=presence;m;m&=m-1){refs.push(Number(stream&1048575n));stream>>=20n;}
    if(stream)throw Error("invalid packed child tail");
    return {tag,head:data&((1n<<27n)-1n),bits:27,refs};
  };
  for(let i=1;i<old.length;i++){const row=parse(old[i]),key=8*row.refs.length+row.tag;
    if(!groups.has(key))groups.set(key,[]);groups.get(key).push([i,row]);}
  const sorted=[...groups].sort((a,b)=>a[0]-b[0]),remap=Array(old.length).fill(0);
  let i=1;for(const [,rows]of sorted)for(const [id] of rows)remap[id]=i++;
  const bank=[7n],fields=[],width=Math.max(1,(old.length-1).toString(2).length),cw=BigInt(width);
  for(const [key,rows] of sorted){
    const {tag,bits=0,refs}=rows[0][1],size=refs.length,base=bank.length,records=[];
    for(const [,r]of rows) {
      let compact=r.data,real=r.data;
      if(size){let small=0n,large=0n;
        for(let j=size-1;j>=0;j--){const v=remap[r.refs[j]];if(!v||v>=2**20)throw Error("bad remap");
          small=(small<<cw)|BigInt(v);large=(large<<20n)|BigInt(v);}
        compact=r.head|(small<<BigInt(bits));real=r.head|(large<<BigInt(bits));
      }
      records.push(compact);bank.push(BigInt(r.tag)+8n*real);
    }
    fields.push({tag,size,bits,base,records});
  }
  if(bank.length!==old.length||new Set(remap).size!==old.length)throw Error("instruction relocation is not bijective");
  for(let id=1;id<old.length;id++){
    const source=parse(old[id]),dest=parse(bank[remap[id]]);
    if(source.tag!==dest.tag||source.head!==dest.head||source.data!==dest.data||
       source.refs.length!==dest.refs.length||source.refs.some((v,j)=>remap[v]!==dest.refs[j]))throw Error("relocated graph advice changed");
  }
  return {...trace,bank,words:root.map(id=>remap[id]),fields,childBits:width};
}

function writeGrowthBank(trace) {
  const {fields,childBits}=trace;
  const txt=[];
  if(fields.some(f=>f.size>=2)){
    txt.push("private def unpackChildren : ℕ → ℕ → ℕ\n  | 0,_ => 0\n"+
      "  | k+1,bits => (bits &&& "+((1n<<BigInt(childBits))-1n)+") ||| (unpackChildren k (bits >>> "+childBits+") <<< 20)\n\n");
  }
  const tree=[];
  fields.forEach((f,i)=>{
    const name="growthGroup"+i;
    const width=Math.max(1,...f.records.map(v=>v.toString(2).length));
    txt.push(literalTable(name,f.records,width));
    const lookup=name+" (i-"+f.base+")";
    const n=f.size<=1?lookup:"(let z := "+lookup+"; (z &&& "+((1n<<BigInt(f.bits))-1n)+") ||| (unpackChildren "+
      f.size+" (z >>> "+f.bits+") <<< "+f.bits+"))";
    tree.push([f.base+f.records.length,"("+n+") * 8 + "+f.tag]);
  });
  function split(lo,hi,pad){if(hi-lo===1)return tree[lo][1];const mid=(lo+hi)>>>1;
    return "if i < "+tree[mid-1][0]+" then\n"+pad+"  "+split(lo,mid,pad+"  ")+"\n"+
      pad+"else\n"+pad+"  "+split(mid,hi,pad+"  ");}
  txt.push("private def growthWord (i : ℕ) : ℕ :=\n  if i = 0 ∨ "+trace.bank.length+" ≤ i then 7 else\n    "+split(0,tree.length,"    ")+"\n\n");
  return txt.join("");
}

function growthTable(trace) {
  const width=xs=>Math.max(1,...xs.map(x=>BigInt(x).toString(2).length));
  const plain=physicalGuards(trace),start=plain.indexOf("private def guardWordData"),end=plain.indexOf("private def before",start);
  if(start<0||end<=start)throw Error("missing sparse program table");
  return (plain.slice(0,start)+literalTable("guardWord",trace.words,width(trace.words))+
      writeGrowthBank(trace)+plain.slice(end))
    .replace("cuts (i j : ℕ) : ℕ × ℕ","programs (i j : ℕ) : ℕ")
    .replaceAll("then (0,0) else","then 0 else")
    .replace("let word := guardWord (firstGuard row + before neighbors j)\n      (word % 4194304,word / 4194304)","guardWord (firstGuard row + before neighbors j)");
}

export function materializeGrowth(original,explicit,distance,depth=3,width=4,bound=21,auditMatrices=false,deletionLimit=5,marksOnly=false) {
  if(marksOnly && deletionLimit!==0)throw Error("marked-shell trees require deletionLimit=0");
  const trace=groupGrowthBank(traceGrowth(original,distance,depth,width,bound,deletionLimit,marksOnly)),counts=Array(7).fill(0);
  if (deletionLimit === 0 && trace.tags[1] !== 0) throw Error("forbidden smaller-graph instruction");
  const exclusionCheck=(i,j,host,source)=>{
    const m=trace.masks[i];
    if(!((m>>>j)&1))return null;
    const entry=trace.words[trace.starts[i]+cardinal(m&((1<<j)-1))];
    const address=auditMatrices?
      matrixAddress(entry,insertMatrixEdge(triangleMatrix(source.graph,source.n),source.pivot,j)):null;
    return validateGrowth(trace.bank,host,entry,trace.fuel,counts,bound,address,marksOnly);
  };
  const output=materialize(original,explicit,distance,trace,{exclusionCheck,guardTable:growthTable(trace)});
  const advice="growthGuard programs growthWord "+trace.fuel+" "+bound;
  output.source=output.source.replace("import DeletionSearch","import GrowthSearch")
    .replaceAll("PhysicalDistance"+distance,(bound===21?"GrowthDistance":"GrowthOrder"+bound+"Distance")+distance)
    .replaceAll("deletionGuard cuts",advice)
    .replaceAll("deletion_search_conclude","growth_search_conclude")
    .replaceAll("independent smaller cuts db","independent smaller programs growthWord "+trace.fuel+" db");
  if(/\b(cuts|deletionGuard|deletion_search_conclude)\b/.test(output.source))throw Error("stale deletion decoder");
  output.evidence=Object.assign(output.evidence,{depth,width,fuel:trace.fuel,program_roots:trace.words.length,
    database_rows:trace.bank.length-1,kinds:trace.tags,checked_nodes:counts});
  return output;
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [, ,originalFile,explicitFile,manifestFile,dArg,destination,capArg]=process.argv, d=Number(dArg),bound=Number(capArg??21);
  if(!Number.isInteger(d)||d<2||d>9||!Number.isInteger(bound)||bound<d+1||bound>21||!destination)throw Error("expected original, explicit, manifest, distance and destination");
  const original=readFileSync(originalFile,"utf8"),explicit=readFileSync(explicitFile,"utf8"),manifest=JSON.parse(readFileSync(manifestFile,"utf8"));
  const digest=s=>createHash("sha256").update(s,"utf8").digest("hex");
  if(digest(original)!==manifest.numerical_sources.find(x=>x.distance===d).original_sha256 ||
     digest(explicit)!==manifest.targets.find(x=>x.distance===d).sha256)throw Error("original source differs");
  const output=materializeGrowth(original,explicit,d,3,4,bound);
  writeFileSync(destination,output.source,"utf8");
  console.log(JSON.stringify({distance:d,source_bytes:Buffer.byteLength(output.source),source_sha256:digest(output.source),...output.evidence}));
}
