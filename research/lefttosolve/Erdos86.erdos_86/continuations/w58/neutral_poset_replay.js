// Exact integer replay; no external packages.
function replay() {
 const pop=x=>{let s=0;while(x){x&=x-1;s++}return s};
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 function graphFamily(name,n,edges,axisGroups){
  const lim=1<<edges.length, matchings=[];
  for(let m=0;m<lim;m++){
   let seen=0,valid=true;
   for(let k=0;k<edges.length;k++)if(m>>k&1){
    const [u,v]=edges[k],b=(1<<u)|(1<<v);
    if(seen&b){valid=false;break}seen|=b;
   }
   if(valid)matchings.push(m);
  }
  const nu=[],ess=[],chosen=[];
  for(let g=0;g<lim;g++){
   let max=-1,common=0,M=0;
   for(const m of matchings)if((m&g)===m){
    const sz=pop(m);if(sz>max){max=sz;common=m;M=m}else if(sz===max)common&=m;
   }
   nu.push(max);ess.push(common);chosen.push(M);
  }
  const stats={name,graphs:lim,ambientMatchings:matchings.length,neutralAssignments:0,antichainChecks:0,exactPathCoverChecks:0,restrictedPathChecks:0};
  for(let g=0;g<lim;g++){
   const M=chosen[g],m=nu[g],pairs=[],id=Array(n).fill(-1);
   for(let k=0;k<edges.length;k++)if(M>>k&1){
    const [u,v]=edges[k];id[u]=id[v]=pairs.length;pairs.push(k);
   }
   let nodes=m,A=0,B=0;
   const U=new Set(edges.map(e=>e[0]));
   for(let x=0;x<n;x++)if(id[x]<0){id[x]=nodes;if(U.has(x))A|=1<<nodes;else B|=1<<nodes;nodes++}
   const arcs=removed=>{
    const adj=Array(nodes).fill(0);
    for(let k=0;k<edges.length;k++)if((g>>k&1)&&!(M>>k&1)&&!(removed>>k&1)){
     const [u,v]=edges[k];adj[id[u]]|=1<<id[v];
    }
    return adj;
   };
   const adj=arcs(0),reach=adj.slice();
   for(let k=0;k<nodes;k++)for(let a=0;a<nodes;a++)if(reach[a]>>k&1)reach[a]|=reach[k];
   let fromA=0;for(let a=0;a<nodes;a++)if(A>>a&1)fromA|=reach[a];
   assert(!(fromA&B),"augmenting path");
   let essential=0;
   for(let a=0;a<m;a++)if(!(fromA>>a&1)&&!(reach[a]>>a&1)&&!(reach[a]&B))essential|=1<<a;
   const toEdges=d=>pairs.reduce((s,k,a)=>s|((d>>a&1)<<k),0);
   assert(toEdges(essential)===ess[g],"essential classification "+name+" "+g);
   const realized=new Set();
   for(let W=0;W<1<<n;W++){
    let D=0;
    for(let k=0;k<edges.length;k++)if(g>>k&1){
     const [u,v]=edges[k];if((W>>u&1)&&(W>>v&1))D|=1<<k;
    }
    if(pop(W)-pop(D)===n-m){realized.add(D);stats.neutralAssignments++}
   }
   function pathDP(adj){
    const masks=new Set();
    function visit(a,mask){
     masks.add(mask);
     for(let b=0;b<m;b++)if((adj[a]>>b&1)&&!(mask>>b&1))visit(b,mask|1<<b);
    }
    for(let a=0;a<m;a++)visit(a,1<<a);
    const dp=Array(1<<m).fill(m+1);dp[0]=0;
    for(let s=0;s<1<<m;s++)if(dp[s]<=m)for(const p of masks)if(!(p&s))dp[s|p]=Math.min(dp[s|p],dp[s]+1);
    return F=>{let best=m+1;for(let s=0;s<1<<m;s++)if((s&F)===F)best=Math.min(best,dp[s]);return best};
   }
   const cover=pathDP(adj);
   for(let d=0;d<1<<m;d++){
    let antichain=(d&essential)===d;
    for(let a=0;a<m;a++)if((d>>a&1)&&(reach[a]&d))antichain=false;
    assert(realized.has(toEdges(d))===antichain,"antichain equivalence "+name+" "+g+" "+d);
    stats.antichainChecks++;
    if((d&essential)===d){
     const gap=m-nu[g&~toEdges(d)];
     assert(cover(d)===gap,"exact deletion/path cover "+name+" "+g+" "+d);
     stats.exactPathCoverChecks++;
    }
   }
   for(const d of realized)assert((d&M)===d,"nonmatching neutral conflict");
   const restrictions=axisGroups?Array.from({length:1<<axisGroups.length},(_,s)=>axisGroups.reduce((r,b,k)=>r|((s>>k&1)?b:0),0)):Array.from({length:lim},(_,s)=>s).filter(s=>(s&g)===s);
   for(const rm of restrictions){
    let F=0;for(let a=0;a<m;a++)if((essential>>a&1)&&(rm>>pairs[a]&1))F|=1<<a;
    const gap=m-nu[g&~rm];
    assert(pathDP(arcs(rm))(F)<=gap,"restricted disjoint paths");
    stats.restrictedPathChecks++;
   }
  }
  return stats;
 }
 function cube(n){
  const edges=[],index=new Map(),faces=[];
  for(let j=0;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>j&1)){
   index.set(j+":"+x,edges.length);edges.push([j,x,x|1<<j]);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){
   const ids=[index.get(i+":"+x),index.get(i+":"+(x|1<<j)),index.get(j+":"+x),index.get(j+":"+(x|1<<i))];
   faces.push({i,j,x,ids,mask:ids.reduce((a,b)=>a|1n<<BigInt(b),0n)});
  }
  return {n,edges,index,faces};
 }
 const q=cube(3),qEdges=q.edges.map(([j,x,y])=>pop(x)%2?[y,x]:[x,y]),groups=[0,0,0];
 q.edges.forEach(([j],k)=>groups[j]|=1<<k);
 const k33=[];for(let a=0;a<3;a++)for(let b=3;b<6;b++)k33.push([a,b]);
 const results=[graphFamily("Q3 site subgraphs",8,qEdges,groups),graphFamily("K3,3 subgraphs",6,k33,null)];
 results.push(graphFamily("five matched pairs with bottleneck arcs",10,[[0,5],[1,6],[2,7],[3,8],[4,9],[0,7],[1,7],[2,8],[2,9]],[15,496]));
 const bit=(h,k)=>Number(h>>BigInt(k)&1n);
 const isSquareFree=(c,h)=>c.faces.every(f=>(f.mask&h)!==f.mask);
 const popBig=h=>{let n=0;while(h){h&=h-1n;n++}return n};
 const gs={graphs:0,optimalAxes:0,neutralRepairs:0,positiveConflictRepairs:0,variants:0,emptyExpectationChecks:0,strictlyBetterThanAllHorizontalDeletionVariants:0,firstStrictExample:null};
 function checkGraph(c,H){
  const n=c.n, original=popBig(H);gs.graphs++;
  for(let i=0;i<n;i++){
   const sites=[];for(let x=0;x<1<<n;x++)if(!(x>>i&1))sites.push(x);
   const K=sites.length,loc=new Map(sites.map((x,a)=>[x,a])),ci=sites.map(x=>c.index.get(i+":"+x));
   let T=0,base=H;for(let a=0;a<K;a++){if(bit(H,ci[a]))T|=1<<a;base&=~(1n<<BigInt(ci[a]))}
   const L=[];
   for(let j=0;j<n;j++)if(j!==i)for(const x of sites)if(!(x>>j&1)){
    const a=c.index.get(j+":"+x),b=c.index.get(j+":"+(x|1<<i));
    if(bit(H,a)&&bit(H,b))L.push({sites:(1<<loc.get(x))|(1<<loc.get(x|1<<j)),ids:[ci[loc.get(x)],ci[loc.get(x|1<<j)],a,b]});
   }
   let alpha=0;
   for(let W=0;W<1<<K;W++)if(!L.some(e=>(W&e.sites)===e.sites))alpha=Math.max(alpha,pop(W));
   if(pop(T)!==alpha)continue;
   gs.optimalAxes++;
   for(let W=0;W<1<<K;W++){
    const D=L.filter(e=>(W&e.sites)===e.sites);
    if(pop(W)-D.length!==alpha)continue;
    gs.neutralRepairs++;
    if(!D.length)continue;
    gs.positiveConflictRepairs++;
    let occupied=0;
    for(const e of D){assert(!(occupied&e.sites),"nonmatching D");occupied|=e.sites}
    let union=base;for(let a=0;a<K;a++)if(W>>a&1)union|=1n<<BigInt(ci[a]);
    const gadgets=D.map(e=>e.ids.reduce((a,b)=>a|1n<<BigInt(b),0n));
    const variable=gadgets.reduce((a,b)=>a|b,0n);
    const full=c.faces.filter(f=>(f.mask&union)===f.mask);
    assert(full.length===gadgets.length&&full.every(f=>gadgets.includes(f.mask)),"union full faces");
    const total=4**D.length;
    let predicted=0;
    for(const f of c.faces)if(!gadgets.includes(f.mask)&&!(f.mask&union&~variable)){
     const r=gadgets.filter(g=>!!(f.mask&g)).length;
     assert(gadgets.every(g=>popBig(f.mask&g)<=1),"distinct square intersects twice");
     predicted+=4**(D.length-r);
    }
    let actual=0,min=Infinity,hmin=Infinity,best=null;
    for(let s=0;s<total;s++){
     let h=union,horizontal=true;
     for(let k=0;k<D.length;k++){
      const choice=(s>>(2*k))&3;
      if(choice<2)horizontal=false;
      h&=~(1n<<BigInt(D[k].ids[choice]));
     }
     assert(popBig(h)===original&&isSquareFree(c,h),"bad gadget variant");
     const empty=c.faces.filter(f=>!(f.mask&h)).length;
     actual+=empty;if(empty<min){min=empty;best=h}if(horizontal)hmin=Math.min(hmin,empty);
     gs.variants++;
    }
    assert(actual===predicted,"empty expectation identity");
    gs.emptyExpectationChecks++;
    if(min<hmin){
     gs.strictlyBetterThanAllHorizontalDeletionVariants++;
     if(!gs.firstStrictExample)gs.firstStrictExample={n,graph:"0x"+H.toString(16),axis:i,crossingMask:W,conflictMasks:gadgets.map(g=>"0x"+g.toString(16)),allChoicesMin:min,horizontalOnlyMin:hmin,best:"0x"+best.toString(16)};
    }
   }
  }
 }
 for(let h=0;h<4096;h++)if(isSquareFree(q,BigInt(h)))checkGraph(q,BigInt(h));
 const q4=cube(4),all4=(1n<<32n)-1n,seen=new Set();
 function perfect(remaining,missing){
  if(!remaining){
   const h=all4&~missing;
   if(isSquareFree(q4,h)){seen.add(h.toString());checkGraph(q4,h)}return;
  }
  let x=0;while(!(remaining>>x&1))x++;
  for(let j=0;j<4;j++){
   const y=x^(1<<j);
   if(remaining>>y&1)perfect(remaining&~(1<<x)&~(1<<y),missing|1n<<BigInt(q4.index.get(j+":"+Math.min(x,y))));
  }
 }
 perfect(65535,0n);assert(seen.size===8,"Q4 max count");
 for(const h of [0xc7bbc42an,0xe5bbc42an,0x1fef74dcn,0xd6bddb6dn]){assert(isSquareFree(q4,h),"Q4 fixture");checkGraph(q4,h)}
 return {matchingPosets:results,gadgetProduct:gs};
}
console.log(JSON.stringify(replay(),null,2));
