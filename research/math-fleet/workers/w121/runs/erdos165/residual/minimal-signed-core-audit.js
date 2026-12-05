"use strict";
function audit(){
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const bits=x=>{let a=[];for(;x;x&=x-1)a.push(31-Math.clz32(x&-x));return a};
function* subsets(x){for(let y=x;;y=(y-1)&x){yield y;if(!y)break}}
const counts={graphs:0,maximumSets:0,splitPunctures:0,signings:0,minimalCores:0,eraseChecks:0,supportChecks:0,treeChecks:0,edgeExtensionChecks:0,mixedCores:0,maxCycleRankLowerBound:0,targetedSignings:0,arbitraryFamilies:0,arbitraryEdgeChecks:0};
function assert(ok,msg){if(!ok)throw Error(msg)}
function rainbow(fam,n,forced=-1,edge=null){
 const p=Array.from({length:n},(_,i)=>i);
 function root(a,p){while(a!==p[a])a=p[a];return a}
 function recur(i,p){if(i===fam.length)return true;for(const [a,b] of i===forced?[edge]:fam[i].edges){let x=root(a,p),y=root(b,p);if(x===y)continue;let q=p.slice();q[x]=y;if(recur(i+1,q))return true}return false}
 return recur(0,p)
}
function supportHall(fam){
 for(let j=1;j<(1<<fam.length);j++){let u=0;for(const i of bits(j))u|=fam[i].support;if(pop(u)<pop(j)+1)return false}return true
}
function edgeCriterion(fam,i,e){
 const both=(1<<e[0])|(1<<e[1]);
 for(let j=1;j<(1<<fam.length);j++){if(j&(1<<i))continue;let u=0;for(const k of bits(j))u|=fam[k].support;if((u&both)===both&&pop(u)===pop(j)+1)return false}return true
}
function check(adj,S,X,Y,sgn,ind,rank,targeted=false){
 const n=adj.length, O=((1<<n)-1)&~(S|Y), F=S&~X;
 function blockers(U){let A=0,B=0;for(const x of bits(F)){if(adj[x]&U)A|=1<<x}for(const x of bits(X)){let T=adj[x]&U;if((T&sgn[x])&&(T&~sgn[x]))B|=1<<x}return [A,B]}
 if(targeted)counts.targetedSignings++;else counts.signings++;
 for(const U of subsets(O)){if(!ind[U])continue;let [A,B]=blockers(U),C=A|B;if(pop(C)>=pop(U))continue;
  let minimal=true;for(const T of subsets(U)){if(T===U)continue;let [a,b]=blockers(T);if(pop(a|b)<pop(T)){minimal=false;break}}if(!minimal)continue;
  counts.minimalCores++;if(B)counts.mixedCores++;
  assert(pop(C)+1===pop(U),"exact deficit");
  for(const u of bits(U)){let [a,b]=blockers(U&~(1<<u));assert(a===A&&b===B,"erase persistence");counts.eraseChecks++;if(pop(U)>1)assert(adj[u]&A,"singleton unsplit")}
  let fam=[],edges=0,oldContact=0;
  for(const c of bits(S))if(adj[c]&U)oldContact|=1<<c;
  assert(pop(oldContact)>=pop(U),"old Hall");
  assert((oldContact&~C&X)!==0,"additional mono split");
  for(const c of bits(C)){let trace=adj[c]&U,vs=bits(trace),es=[];edges+=vs.length;
   if(B&(1<<c)){assert(pop(trace&sgn[c])>=2&&pop(trace&~sgn[c])>=2,"mixed persistence")}else assert(vs.length>=2,"unsplit persistence");
   for(let i=0;i<vs.length;i++)for(let j=i+1;j<vs.length;j++){let a=vs[i],b=vs[j];if(!(B&(1<<c))||Boolean(sgn[c]&(1<<a))!==Boolean(sgn[c]&(1<<b)))es.push([a,b])}
   fam.push({support:trace,edges:es})
  }
  for(let J=1;J<(1<<fam.length);J++){let T=0;for(const i of bits(J))T|=fam[i].support;assert(pop(T)>=pop(J)+1,"support expansion");counts.supportChecks++}
  assert(rainbow(fam,n),"rainbow tree");counts.treeChecks++;
  const cycleRank=edges-pop(U)-pop(C)+1;
  assert(cycleRank>=2*pop(B),"cycle rank");counts.maxCycleRankLowerBound=Math.max(counts.maxCycleRankLowerBound,2*pop(B));
  for(let i=0;i<fam.length;i++)for(const e of fam[i].edges){assert(rainbow(fam,n,i,e)===edgeCriterion(fam,i,e),"forced edge");counts.edgeExtensionChecks++}
 }
}
for(let n=0;n<=5;n++){
 let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
 for(let g=0;g<(1<<es.length);g++){
  let adj=Array(n).fill(0),tf=true;
  for(const i of bits(g)){const [u,v]=es[i];if(adj[u]&adj[v]){tf=false;break}adj[u]|=1<<v;adj[v]|=1<<u}
  if(!tf)continue;counts.graphs++;const all=(1<<n)-1,ind=Array(1<<n).fill(false);let rank=0;
  for(let U=0;U<=all;U++){ind[U]=bits(U).every(u=>!(adj[u]&U));if(ind[U])rank=Math.max(rank,pop(U))}
  for(let S=0;S<=all;S++){if(!ind[S]||pop(S)!==rank)continue;counts.maximumSets++;
   for(const X of subsets(S)){if(!X)continue;for(const Y of subsets(all&~S)){
    counts.splitPunctures++;let incid=[];for(const x of bits(X))for(const u of bits(adj[x]&~Y))incid.push([x,u]);
    for(let t=0;t<(1<<incid.length);t++){let sgn=Array(n).fill(0);for(const i of bits(t)){let [x,u]=incid[i];sgn[x]|=1<<u}check(adj,S,X,Y,sgn,ind,rank)}
   }}
  }
 }
}
for(let a=4;a<=8;a++){
 const n=2*a,S=(1<<a)-1,O=S<<a,adj=Array.from({length:n},(_,i)=>i<a?O:S),ind=Array.from({length:1<<n},(_,m)=>(m&S)===0||(m&O)===0);
 // Complete bipartite targeted instances: one monochromatic split blocker,
 // other split blockers balanced (all use the same two sign classes).
 for(let xcount=2;xcount<=a;xcount++){
  const X=(1<<xcount)-1,sgn=Array(n).fill(0),half=((1<<Math.floor(a/2))-1)<<a;
  for(let x=1;x<xcount;x++)sgn[x]=half;
  check(adj,S,X,0,sgn,ind,a,true)
 }
}
// Independently test the support-forest criterion on arbitrary connected
// colored graphs on four vertices (including repeated colors).
const n=4,all=15,es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
const choices=[];
for(let m=1;m<(1<<es.length);m++){let edges=bits(m).map(i=>es[i]),support=0;for(let [u,v] of edges)support|=(1<<u)|(1<<v);let reached=1<<edges[0][0],old=0;while(old!==reached){old=reached;for(let [u,v] of edges)if(reached&((1<<u)|(1<<v)))reached|=(1<<u)|(1<<v)}if(reached===support)choices.push({support,edges})}
function family(f,start){
 if(f.length){const h=supportHall(f),b=rainbow(f,n);assert(h===b,"general rainbow criterion");counts.arbitraryFamilies++;
  if(h)for(let i=0;i<f.length;i++)for(const e of f[i].edges){assert(rainbow(f,n,i,e)===edgeCriterion(f,i,e),"general forced-edge criterion");counts.arbitraryEdgeChecks++}
 }
 if(f.length===4)return;for(let i=start;i<choices.length;i++)family([...f,choices[i]],i)
}
family([],0);
return {...counts,passed:true}
}
console.log(JSON.stringify(audit(), null, 2));
