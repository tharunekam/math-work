import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {closeOblongs} from "./nested_square_complements.mjs";
import {refineSquares} from "./refine_square_inventories.mjs";

/** Exact cover by any number of pairwise disjoint nonempty square inventories.
 * A full single board is removed at the start, enforcing at least two boards. */
export function coverPrefix(inventories,n) {
  const full=(1n<<BigInt(n))-1n;
  const byLabel=Array.from({length:n},()=>[]);
  let eligible=0;
  for(const mask of inventories){
    if(mask<=0n || mask>=full) continue;
    eligible++;
    for(let m=mask;m;m&=m-1n){
      const bit=m&-m;
      byLabel[bit.toString(2).length-1].push(mask);
    }
  }
  const labels=Array.from({length:n},(_,i)=>i)
    .sort((a,b)=>byLabel[a].length-byLabel[b].length || b-a);
  const dead=new Set(),chosen=[];
  let visits=0,subsetTests=0,cached=0;
  function search(left){
    visits++;
    if(!left) return true;
    if(dead.has(left)){cached++;return false;}
    let options=null;
    for(const k of labels) {
      if(!(left & (1n<<BigInt(k)))) continue;
      const feasible=[];
      for(const board of byLabel[k]){
        subsetTests++;
        if((board&left)===board) feasible.push(board);
        if(options && feasible.length>=options.length) break;
      }
      if(!feasible.length){dead.add(left);return false;}
      if(!options || feasible.length<options.length) options=feasible;
      if(options.length===1) break;
    }
    for(const board of options){
      chosen.push(board);
      if(search(left^board)) return true;
      chosen.pop();
    }
    dead.add(left);
    return false;
  }
  const found=search(full);
  return {n,eligible,visits,subsetTests,cached,dead:dead.size,
    witness:found?chosen.map(x=>x.toString(16)):null};
}

/** Exact graph of pairwise disjoint physical square inventories. The signature
 * selects frequent labels; every edge is then verified on the entire mask. */
export function disjointGraph(rows,limit) {
  const n=rows.length, counts=Array(limit).fill(0),masks=rows.map(x=>BigInt("0x"+x));
  for(const m of masks)for(let z=m;z;z&=z-1n)counts[(z&-z).toString(2).length-1]++;
  const labels=Array.from({length:limit},(_,i)=>i).sort((a,b)=>counts[b]-counts[a]).slice(0,14);
  const signature=m=>labels.reduce((s,k,j)=>s+(Number((m>>BigInt(k))&1n)<<j),0);
  const sig=masks.map(signature),buckets=Array.from({length:16384},()=>[]);
  const adj=Array.from({length:n},()=>[]);
  let checked=0,edges=0;
  for(let i=0;i<n;i++){
    const free=16383^sig[i];
    for(let key=free;;key=(key-1)&free){
      for(const j of buckets[key]){
        checked++;
        if(masks[i]&masks[j]) continue;
        adj[i].push(j);adj[j].push(i);edges++;
      }
      if(key===0)break;
    }
    buckets[sig[i]].push(i);
  }
  return {adj,checked,edges,labels:labels.map(k=>k+1)};
}
export function residualCliques(rows,sides,adj,limit) {
  const masks=rows.map(x=>BigInt("0x"+x)), weights=sides.map(s=>s*s);
  const index=Array.from({length:rows.length},(_,i)=>i).sort((a,b)=>adj[a].length-adj[b].length||a-b);
  const rank=new Int32Array(rows.length);index.forEach((id,i)=>rank[id]=i);
  const future=adj.map((ls,id)=>new Set(ls.filter(v=>rank[v]>rank[id])));
  const full=Array.from({length:limit+1},(_,i)=>(1n<<BigInt(i))-1n);
  const totals=full.map((_,i)=>i*(i+1)*(i+2)/3);
  const seen=new Map(),cliques=[],selected=[];
  let arithmetic=0,fit=0;
  function visit(used,area,options) {
    const depth=selected.length;
    cliques[depth]=(cliques[depth]??0)+1;
    if(depth>=2)for(let n=used.toString(2).length;n<=limit;n++){
      const left=full[n]^used, gap=totals[n]-area;
      if(!left || gap<=0)continue;
      const side=Math.sqrt(gap);
      if(!Number.isInteger(side) || side%2)continue;
      arithmetic++;
      if(left.toString(2).length+1>side)continue;
      fit++;
      const key=n+"/"+left.toString(16);
      if(!seen.has(key))seen.set(key,{n,side,mask:left.toString(16),count:left.toString(2).replace(/0/g,"").length,
        anchors:selected.map(i=>[sides[i],rows[i]]),multiplicity:0,anchorCounts:[]});
      const r=seen.get(key);r.multiplicity++;
      if(!r.anchorCounts.includes(depth))r.anchorCounts.push(depth);
    }
    for(let j=0;j<options.length;j++){
      const next=options[j];selected.push(next);
      visit(used|masks[next],area+weights[next],options.slice(j+1).filter(v=>future[next].has(v)));
      selected.pop();
    }
  }
  for(const i of index){
    selected.push(i);
    visit(masks[i],weights[i],[...future[i]].sort((a,b)=>rank[a]-rank[b]));
    selected.pop();
  }
  return {cliques,arithmetic,fit,residuals:[...seen.values()]};
}
if(process.argv[1] && pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
  const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
  const domains=closeOblongs(input.rules,52).domains, rows=[], sides=[], stats=[];
  for(let side=2;side<=222;side+=2){
    if(!input.roots[side])throw Error("missing shape census for "+side);
    const result=refineSquares(input.roots[side],52,domains);
    if(!result.stats.finished)throw Error("incomplete square shape at "+side);
    stats.push({side,...result.stats});
    for(const mask of result.outputs.keys()){rows.push(mask.toString(16));sides.push(side);}
  }
  const g=disjointGraph(rows,52),masks=rows.map(h=>BigInt("0x"+h));
  const covers=Array.from({length:51},(_,i)=>coverPrefix(masks,i+2));
  const next=residualCliques(rows,sides,g.adj,52);
  writeFileSync(process.argv[3],JSON.stringify({stats,boards:masks.length,edges:g.edges,
    cliques:next.cliques,covers,residuals:next.residuals}));
}
