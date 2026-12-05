/* Exact homomorphism search on the admissible supports still uncovered by the
 * earlier Wagner graph table. The target is not vertex-transitive, so every
 * color remains available at the first search vertex. Each retained witness
 * is replayed against every original edge before being emitted. */
function extendTen(sourceEdges,already){
 const targetEdges=[[0,7],[0,8],[0,9],[1,6],[1,8],[1,9],[2,5],[2,7],[2,9],[3,4],[3,6],[3,9],[4,7],[4,8],[5,6],[5,8],[6,7]];
 const ns=Array(16).fill(0),tg=Array(10).fill(0),pop=[0],compat=[0];
 for(const [i,j] of sourceEdges){ns[i]|=1<<j;ns[j]|=1<<i}
 for(const [i,j] of targetEdges){tg[i]|=1<<j;tg[j]|=1<<i}
 const bitIndex=b=>31-Math.clz32(b),items=m=>{const a=[];while(m){const b=m&-m;m^=b;a.push(bitIndex(b))}return a};
 for(let s=1;s<65536;s++)pop[s]=1+pop[s&(s-1)];
 for(let s=1;s<1024;s++)compat[s]=compat[s&(s-1)]|tg[bitIndex(s&-s)];
 function hom(m){
  const vs=items(m),neighbors=ns.map(a=>items(a&m));
  function dfs(dom){
   const todo=vs.slice();
   while(todo.length){const v=todo.pop(),allow=compat[dom[v]];for(const u of neighbors[v]){const next=dom[u]&allow;
     if(!next)return null;if(next!==dom[u]){dom[u]=next;todo.push(u)}}}
   let best=-1;
   for(const v of vs)if(pop[dom[v]]>1&&(best<0||pop[dom[v]]<pop[dom[best]]||(pop[dom[v]]===pop[dom[best]]&&neighbors[v].length>neighbors[best].length)))best=v;
   if(best<0){const phi=dom.map(d=>d?bitIndex(d):0);if(!sourceEdges.every(([v,u])=>!(m>>v&1)||!(m>>u&1)||(tg[phi[v]]>>phi[u]&1)))throw Error('bad map');return phi}
   for(const x of items(dom[best])){const d=dom.slice();d[best]=1<<x;const p=dfs(d);if(p)return p}
   return null;
  }
  return dfs(ns.map((_,i)=>m>>i&1?1023:0));
 }
 const maximal=[],covered={},remain={};let tested=0;
 const positive=[[8,9],[11,12],[9,14],[12,15]].map(([i,j])=>(1<<i)|(1<<j));
 for(let size=16;size>=1;size--)for(let m=65535;m>0;m--){
  if(pop[m]!==size||!(m&255)||!positive.every(p=>p&m)||already.some(a=>(a&m)===m))continue;
  let yes=maximal.some(r=>(m&r.mask)===m);if(!yes){tested++;const phi=hom(m);if(phi){yes=true;maximal.push({mask:m,phi})}}
  const result=yes?covered:remain;result[size]=(result[size]??0)+1;
 }
 return {targetEdges,tested,coveredBeyondBothTables:covered,remaining:remain,mapCount:maximal.length,maximalHomomorphisms:maximal};
}
const fs=require('node:fs'),path=require('node:path');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,'..',name),'utf8'));
const previous=read('support-homomorphisms.json').maximal_homomorphic_masks.concat(read('nine/support-extension.json').maximalHomomorphisms);
const answer=extendTen(read('graph-audit.json').edges,previous.map(x=>x.mask));
process.stdout.write(JSON.stringify(answer)+'\n');
