/** Partition the five marked graph certificates at embeddings of explicit marked graphs.
 * The canonical file hashes bind the prior checked growth banks. This reader replays the
 * ordinary row extensions and embeddings and uses the encoded bank presence for the cuts. */
import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {auditLean} from "./audit_saturated_source.mjs";
import {readPhysical,expandedEncoding} from "./physical_deletion_case.mjs";

function decodeNamedRows(source, d, auditLean, readPhysical, expandedEncoding) {
  const signature = new RegExp("namespace (\\w+)\\.(?:Shell|Direct)Distance"+d+"\\n","g");
  const matches = [...source.matchAll(signature)];
  if (matches.length !== 1) throw Error("expected one complete shell case at distance "+d);
  const section = source.slice(matches[0].index);
  const totalMatch = section.match(/(?:shell|direct_matrix_growth)_search_conclude \(total := (\d+)\) \(root := (\d+)\)/);
  if (!totalMatch) throw Error("missing public conclusion");
  const total=Number(totalMatch[1]),root=Number(totalMatch[2]);
  const mask=k=>(1n<<BigInt(k))-1n;
  const table = name => {
    const constant=section.match(new RegExp("private def "+name+"Data : ℕ := (0x[0-9a-f]+)"));
    const extractor=section.match(new RegExp("\\("+name+"Data >>> \\((\\d+)\\*i\\)\\) &&& (\\d+)"));
    if (!constant || !extractor) throw Error("missing numeric table "+name);
    const data=BigInt(constant[1]), width=Number(extractor[1]), cap=BigInt(extractor[2]);
    if (cap!==mask(width)) throw Error("masked table width differs: "+name);
    return i=>(data>>BigInt(width*i))&cap;
  };
  const literal=section.match(/private def blockData : ℕ := (0x[0-9a-f]+)/);
  if(!literal || !section.includes("explicit") && !source.includes("explicitChanges")) throw Error("missing physical rows");
  const blockData=BigInt(literal[1]),lengthData=table("blockLength"),starts=table("blockStart"),basis=table("base");
  const rowPresence=table("groupPresence"),rowStarts=table("firstGuardRow"),neighborPresence=table("guardPresence");
  const roots=table("firstGuard"),words=table("guardWord");
  const pop=bits=>{let n=0;for(let v=bits;v;v&=v-1n)n++;return n;};
  const program=(i,j)=>{
    const group=Math.floor(i/32),off=i%32,rows=rowPresence(group);
    if(!((rows>>BigInt(off))&1n))return 0n;
    const row=Number(rowStarts(group))+pop(rows&mask(off)),neigh=neighborPresence(row);
    if(!((neigh>>BigInt(j))&1n))return 0n;
    return words(Number(roots(row))+pop(neigh&mask(j)));
  };
  const bases=Array.from({length:Math.ceil(total/32)},(_,i)=>basis(i)),banks=[];
  const graph=[], work=Array(total).fill(0), children=Array.from({length:total},()=>new Set());
  for(let group=0;group<Math.ceil(total/16);group++){
    const begin=Number(starts(group)),end=Number(starts(group+1));if(end<=begin)throw Error("invalid source block offsets");
    let raw=(blockData>>BigInt(begin))&mask(end-begin),sizes=lengthData(group);
    const width=Number(sizes&15n);sizes>>=4n;let used=0;
    for(let j=0;j<16&&16*group+j<total;j++){
      const i=16*group+j,count=Number(sizes&mask(width));sizes>>=BigInt(width);
      const row=readPhysical([raw&mask(count),count],bases[Math.floor(i/32)]);
      (banks[Math.floor(i/32)]??=[]).push(expandedEncoding(row));
      raw>>=BigInt(count);used+=count;
    }
    if(used<end-begin||raw!==0n||sizes!==0n)throw Error("unconsumed row block");
  }
  const probe="namespace Erdos64BoundedCycles.LocalDistance"+d+"\nprivate def bases : Array ℕ := #["+
    bases.map(b=>"0x"+b.toString(16)).join(",")+"]\nlocal_search_conclude (total := "+total+") (root := "+root+")\nnear db witness ["+
    Array.from({length:d+1},(_,i)=>i).join(",")+"]\n";
  const audit=auditLean(probe,{banks,rankless:true,automatic:d===4,sharedLayers:true,ambientCap:21,
    onExtension:(i)=>{work[i]++;},
    checkDeletionHint:(i,j)=>program(i,j)!==0n?"degree_propagation":null,
    onState:(i,n,bits)=>{graph[i]={order:n,mask:"0x"+bits.toString(16)};},
    onReference:(i,child)=>{if(child>=i)throw Error("row index did not decrease");children[i].add(child);}});
  return {root,graph,work,children:children.map(v=>[...v].sort((a,b)=>a-b)),audit};
}

function divideNamedRows(dag, limit, digest) {
  const {root,children,graph,work}=dag;
  const cases=[],patterns=[],cuts=[];
  function reachable(top,blocked) {
    const seen=new Set(),stack=[top];
    while(stack.length){
      const v=stack.pop();
      if(seen.has(v)||blocked.has(v))continue;
      seen.add(v);
      for(const q of children[v])stack.push(q);
    }
    return [...seen].sort((a,b)=>a-b);
  }
  function aggregate(ids){return ids.reduce((sum,v)=>sum+work[v],0);}
  function intervals(ids){const out=[];for(const v of ids){
    if(out.length&&out.at(-1)[1]===v-1)out.at(-1)[1]=v;
    else out.push([v,v]);}return out;}
  function visit(top, excluded) {
    const blocked=new Set(excluded),ids=reachable(top,blocked),weights=aggregate(ids);
    if(ids.length<=limit){
      const id=cases.length;
      const rows=new Set(ids),boundary={};
      for(const v of ids)for(const q of children[v]){
        if(blocked.has(q)){boundary[q]=(boundary[q]||0)+1;continue;}
        if(!rows.has(q))throw Error("uncovered named graph successor");
      }
      cases.push({root:top,excluded:excluded.slice(),rows:ids.length,extensions:weights,
        intervals:intervals(ids),ids_sha256:digest(ids.join("\n")+"\n"),boundary});
      return {leaf:id};
    }
    const idom=new Map(),depth=new Map([[top,0]]),pred=new Map();
    for(const v of ids)for(const q of children[v])if(!blocked.has(q)){
      if(!pred.has(q))pred.set(q,[]);pred.get(q).push(v);}
    function common(a,b){while(a!==b){
      if(depth.get(a)>=depth.get(b))a=idom.get(a);else b=idom.get(b);
    }return a;}
    for(let t=ids.length-2;t>=0;t--){const v=ids[t],ps=pred.get(v);
      if(!ps?.length)throw Error("reachable node lost its incoming references");
      const parent=ps.reduce(common);idom.set(v,parent);depth.set(v,depth.get(parent)+1);}
    const count=new Map(ids.map(v=>[v,1])),cost=new Map(ids.map(v=>[v,work[v]]));
    for(const v of ids){if(v===top)continue;const p=idom.get(v);
      count.set(p,count.get(p)+count.get(v));cost.set(p,cost.get(p)+cost.get(v));}
    let best=null;
    for(const v of ids){
      if(v===top)continue;
      const yes=reachable(v,blocked),positive=aggregate(yes),negative=weights-cost.get(v);
      const score=[Math.max(positive,negative),Math.max(yes.length,ids.length-count.get(v)),
                    yes.length-count.get(v),graph[v].order,v];
      if(!best||score.some((n,i)=>n<best.score[i]&&score.slice(0,i).every((k,j)=>k===best.score[j])))
        best={v,score,positive,negative,yes:yes.length,no:ids.length-count.get(v)};
    }
    if(!best||best.yes>=ids.length||best.no>=ids.length)throw Error("no strict geometric cut");
    const actualNo=reachable(top,new Set([...excluded,best.v]));
    if(actualNo.length!==best.no||aggregate(actualNo)!==best.negative)throw Error("dominator split disagrees with traversal");
    if(!patterns.some(p=>p.id===best.v)){const seen=graph[best.v],edges=[],bits=BigInt(seen.mask);
      for(let x=1,k=0;x<seen.order;x++)for(let y=0;y<x;y++,k++)if((bits>>BigInt(k))&1n)edges.push([x,y]);
      patterns.push({id:best.v,order:seen.order,mask:seen.mask,edges});}
    cuts.push({root:top,excluded:excluded.slice(),diagram:best.v,source_rows:ids.length,
      positive_rows:best.yes,negative_rows:best.no,positive_extensions:best.positive,negative_extensions:best.negative});
    return {diagram:best.v,present:visit(best.v,excluded),absent:visit(top,[...excluded,best.v])};
  }
  if(reachable(root,new Set()).length!==children.length)throw Error("unreachable source rows");
  const tree=visit(root,[]);
  return {distance:dag.audit.distance,root,source_rows:children.length,source_extensions:aggregate([...children.keys()]),
          limit,tree,patterns,cuts,cases,checked_row_occurrences:cases.reduce((n,c)=>n+c.rows,0),
          checked_extensions:cases.reduce((n,c)=>n+c.extensions,0)};
}

const [worker,output]=process.argv.slice(2);
if(!worker||!output)throw Error("expected worker directory and output JSON");
const hash=text=>createHash("sha256").update(text).digest("hex");
const manifest=JSON.parse(readFileSync(join(worker,"publication/all-distances.json"),"utf8"));
const plans={};
for(let d=2;d<=6;d++){
  const file=manifest.rows[d+1],source=readFileSync(join(worker,file.source),"utf8");
  if(hash(source)!==file.sha256||Buffer.byteLength(source)!==file.bytes)throw Error("source changed");
  const decoded=decodeNamedRows(source,d,auditLean,readPhysical,expandedEncoding);
  const result=divideNamedRows(decoded,1000,hash);
  if(result.source_extensions!==decoded.audit.branch_witnesses)throw Error("extension census differs");
  plans[d]={...result,source:file.path,blob:file.blob,sha256:file.sha256,witnesses:decoded.audit.witnesses};
}
writeFileSync(output,JSON.stringify(plans,null,2)+"\n");
