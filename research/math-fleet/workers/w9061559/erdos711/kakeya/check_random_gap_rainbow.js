// Deterministic finite arithmetic audit; not Lean or proof of the rainbow Turan theorem.
function audit(){
 const counts={families:0,primeFamilies:0,otherFamilies:0,hugeOffsets:0,fullEdges:0,fullRainbowCycles:{4:0,6:0,8:0},gapAssignments:0,properEdgeChecks:0,parallelChecks:0,cycleSurvivalChecks:0,arithmeticRelationChecks:0,positiveControls:0,collapseRemoved:0,vertexSubsets:0,failures:0};
 const ck=(b,m)=>{if(!b)throw Error(m)};let seed=7119061559>>>0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const prime=x=>{if(x<2)return false;for(let d=2;d*d<=x;d++)if(x%d===0)return false;return true};
 const tau=x=>{let t=0;for(let d=1;d*d<=x;d++)if(x%d===0)t+=d*d===x?1:2;return t};
 function cycles(edges,n,maxLen=8){
  const adj=Array.from({length:n},()=>[]);for(const e of edges){adj[e.u].push([e.v,e]);adj[e.v].push([e.u,e])}
  const out=[];for(let start=0;start<n;start++){
   const used=new Set([start]),colors=new Set(),path=[],vertices=[start];
   function dfs(v){for(const [w,e] of adj[v]){
    if(colors.has(e.row))continue;
    if(w===start){const l=path.length+1;if(l>=4&&l%2===0&&l<=maxLen&&vertices[1]<v)out.push({edges:[...path,e],vertices:[...vertices]});continue}
    if(w<start||used.has(w)||path.length+1>=maxLen)continue;
    used.add(w);colors.add(e.row);path.push(e);vertices.push(w);dfs(w);vertices.pop();path.pop();colors.delete(e.row);used.delete(w);
   }}dfs(start);
  }return out;
 }
 function family(ds,as,k,control=0){
  counts.families++;const isp=ds.every(d=>prime(d)&&d>k);counts[isp?"primeFamilies":"otherFamilies"]++;if(as.some(a=>a>10n**20n||a<-(10n**20n)))counts.hugeOffsets++;
  const G=[];for(let t=Math.ceil(k/4);t<=Math.floor(k/2);t++)G.push(t);
  const g=G.length,m=ds.length,sites=[],ids=new Map(),edges=[];
  function id(x){const v=x.toString();if(!ids.has(v)){ids.set(v,sites.length);sites.push(x)}return ids.get(v)}
  for(let row=0;row<m;row++){for(let i=0;i<k;i++)id(as[row]+BigInt(ds[row]*i));for(const t of G)for(let i=0;i<t;i++)edges.push({u:id(as[row]+BigInt(ds[row]*i)),v:id(as[row]+BigInt(ds[row]*(i+t))),row,t,i})}
  counts.fullEdges+=edges.length;const maxLen=Math.min(8,m),all=cycles(edges,sites.length,maxLen),tot={4:0,6:0,8:0},rel=new Set();
  for(const c of all){
   const l=c.edges.length;tot[l]++;counts.fullRainbowCycles[l]++;let sum=0n;const sig=[];
   for(let j=0;j<l;j++){const e=c.edges[j],diff=sites[c.vertices[(j+1)%l]]-sites[c.vertices[j]];ck(diff===BigInt(e.t*ds[e.row])||diff===-BigInt(e.t*ds[e.row]),"signed gap");sum+=diff;sig.push(`${e.row}:${diff>0n?e.t:-e.t}`)}
   ck(sum===0n,"relation");counts.arithmeticRelationChecks++;
   if(isp){const rev=sig.slice().reverse().map(z=>{const [r,t]=z.split(":");return `${r}:${-Number(t)}`});const rot=x=>x.map((_,i)=>x.slice(i).concat(x.slice(0,i)).join(","));const key=rot(sig).concat(rot(rev)).sort()[0];ck(!rel.has(key),"prime relation duplicate");rel.add(key)}
  }
  if(control){ck(tot[control]>0,"missing positive control "+control);counts.positiveControls++}
  const observed={4:0,6:0,8:0},gaps=Array(m).fill(G[0]);
  function visit(j){
   if(j<m){for(const t of G){gaps[j]=t;visit(j+1)}return}
   counts.gapAssignments++;const selected=edges.filter(e=>e.t===gaps[e.row]),incident=new Set(),parallel=new Map();
   ck(selected.length===gaps.reduce((a,b)=>a+b,0),"selected edge count");
   for(const e of selected){for(const v of [e.u,e.v]){const key=`${v},${e.row}`;ck(!incident.has(key),"not proper");incident.add(key);counts.properEdgeChecks++}
    const key=e.u<e.v?`${e.u},${e.v}`:`${e.v},${e.u}`;if(!parallel.has(key))parallel.set(key,[]);parallel.get(key).push(e)}
   for(const es of parallel.values()){const e=es[0];ck(es.length<=(isp?1:tau(Number(sites[e.v]-sites[e.u]))),"parallel bound");counts.parallelChecks++;counts.collapseRemoved+=es.length-1}
   const surviving=all.filter(c=>c.edges.every(e=>gaps[e.row]===e.t)),actual=cycles(selected,sites.length,maxLen),collapsed=cycles([...parallel.values()].map(es=>es[0]),sites.length,maxLen);
   for(const l of [4,6,8]){const a=actual.filter(c=>c.edges.length===l).length,b=surviving.filter(c=>c.edges.length===l).length,c=collapsed.filter(c=>c.edges.length===l).length;ck(a===b&&c<=a,"cycle survival/collapse");observed[l]+=a;counts.cycleSurvivalChecks++}
  }visit(0);
  for(const l of [4,6,8])if(l<=m){ck(observed[l]===tot[l]*g**(m-l),"gap probability");counts.cycleSurvivalChecks++}
 }
 family([11,13,17,19],[0n,34n,0n,22n],8,4);
 family([11,19,23,37,13,17,29,31],[0n,22n,60n,106n,154n,120n,62n,0n],8,8);
 family([11,23,29,13,19,31],[0n,22n,68n,100n,62n,0n],8,6);
 family([2,3,4,6],[0n,0n,0n,0n],8);
 for(let z=0;z<36;z++){const k=8+rnd(3),m=4+rnd(3),isp=z%2===0,ds=[];while(ds.length<m){const d=isp?[11,13,17,19,23,29,31,37,41][rnd(9)]:1+rnd(15);if(!ds.includes(d))ds.push(d)}const shift=z%6===0?10n**50n:0n;family(ds,ds.map(d=>shift+BigInt(rnd(21)-10)*BigInt(z%3===0?1:d)),k)}
 const e=[];for(let u=0;u<4;u++)for(let v=4;v<8;v++)e.push({u,v,row:(u+v)%4,t:1,i:0});const all=cycles(e,8);
 for(let mask=0;mask<256;mask++){const es=e.filter(x=>(mask>>x.u&1)&&(mask>>x.v&1)),a=cycles(es,8),b=all.filter(c=>c.vertices.every(v=>mask>>v&1));ck(a.length===b.length,"vertex subset survival");counts.vertexSubsets++}
 return counts;
}
console.log(JSON.stringify(audit(),null,2));
