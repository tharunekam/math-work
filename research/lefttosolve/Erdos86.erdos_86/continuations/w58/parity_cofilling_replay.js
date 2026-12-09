'use strict';
function replay(){
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 let seed=20261209;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const report={schema:1,cochains:0,exact_orbit_minima:0,orders:0,root_gauges:0,per_row_bounds:0,subset_cover_checks:0,weighted_bounds:0,sharp_matching_examples:0,all_odd_examples:0,graph_pairs:0};
 function geometry(n){
  const V=1<<n,W=V/2,edges=[],squares=[],idx=Array.from({length:n},()=>Array(V));
  for(let i=0;i<n;i++)for(let x=0;x<V;x++)if(!(x>>i&1)){idx[i][x]=idx[i][x^(1<<i)]=edges.length;edges.push([i,x,x^(1<<i)])}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<V;x++)if(!(x&(1<<i|1<<j)))squares.push([i,j,idx[i][x],idx[i][x^(1<<j)],idx[j][x],idx[j][x^(1<<i)]]);
  return {n,V,W,edges,squares,idx};
 }
 function perm(xs){if(!xs.length)return [[]];return xs.flatMap((x,i)=>perm(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
 function syndrome(g,b){let D=Array.from({length:g.n},()=>Array(g.n).fill(0));for(const [i,j,a,c,d,e] of g.squares)if(b[a]^b[c]^b[d]^b[e])D[i][j]=++D[j][i];return D}
 function gauge(g,b,order,root){
   const z=Array(g.V).fill(0);
   for(let x=0;x<g.V;x++){let y=root;for(const i of order)if((x^y)>>i&1){z[x]^=b[g.idx[i][y]];y^=1<<i}}
   const d=Array(g.n).fill(0);
   for(let e=0;e<g.edges.length;e++){const [i,x,y]=g.edges[e];d[i]+=b[e]^z[x]^z[y]}
   return d;
 }
 function exact(g,b,w){let best=Infinity;for(let bits=0;bits<(1<<(g.V-1));bits++){let s=0;for(let e=0;e<g.edges.length;e++){const [i,x,y]=g.edges[e];s+=w[i]*(b[e]^((bits>>>(x-1))&Number(x>0)&1)^((bits>>>(y-1))&Number(y>0)&1))}best=Math.min(best,s)}return best}
 function check(g,b,w,orders,brute){
   const {n,V,W}=g,D=syndrome(g,b),sum=(a)=>a.reduce((x,y)=>x+y,0);
   report.cochains++;
   let bestUpper=Infinity;
   for(const o of orders){
     let sums=Array(n).fill(0),best=Infinity,bd=0;
     for(let t=0;t<n;t++)bd+=w[o[t]]*Math.min(W/2,sum(o.slice(t+1).map(j=>D[o[t]][j])));
     for(let root=0;root<V;root++){
       const d=gauge(g,b,o,root);
       for(let i=0;i<n;i++)sums[i]+=d[i];
       best=Math.min(best,sum(d.map((v,i)=>w[i]*Math.min(v,W-v))));
       report.root_gauges++;
     }
     for(let t=0;t<n;t++){let i=o[t];assert(sums[i]<=V*sum(o.slice(t+1).map(j=>D[i][j])),"row filling");report.per_row_bounds++}
     assert(best<=bd,"capped weighted bound");report.orders++;report.weighted_bounds++;
     bestUpper=Math.min(bestUpper,bd);
   }
   // Exact subset recursion: each transition chooses first remaining axis.
   const dp=Array(1<<n).fill(0);
   for(let S=1;S<(1<<n);S++){dp[S]=Infinity;for(let i=0;i<n;i++)if(S>>i&1){let T=S^(1<<i);dp[S]=Math.min(dp[S],dp[T]+w[i]*Math.min(W/2,sum(D[i].filter((_,j)=>T>>j&1))))}}
   if(orders.length===perm(Array.from({length:n},(_,i)=>i)).length)assert(dp[(1<<n)-1]===bestUpper,"subset DP");
   if(brute){const m=exact(g,b,w);assert(m<=dp[(1<<n)-1],"exact minimum exceeds bound");report.exact_orbit_minima++}
   for(let S=0;S<(1<<n);S++){
     let cover=true;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(D[i][j]&&!(S&(1<<i|1<<j)))cover=false;
     const o=Array.from({length:n},(_,i)=>i).sort((i,j)=>(S>>j&1)-(S>>i&1)||i-j);
     const d=gauge(g,b,o,0);
     if(cover)assert(d.every((v,i)=>(S>>i&1)||v===0),"cover gauge");
     // Necessity for this and all other possible correction masks follows by square incidence.
     for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)assert(D[i][j]<=d[i]+d[j],"pair lower bound");
     report.subset_cover_checks++;
   }
   return dp[(1<<n)-1];
 }
 for(let n=2;n<=5;n++){
   const g=geometry(n),xs=Array.from({length:n},(_,i)=>i),orders=perm(xs);
   if(n<=3){for(let mask=0;mask<(1<<g.edges.length);mask++){const b=g.edges.map((_,e)=>mask>>e&1);check(g,b,xs.map(i=>i+1),orders,true)}}
   else{
     for(let t=0;t<(n===4?48:20);t++){
       const b=g.edges.map(()=>rnd()>>>31),w=xs.map(()=>1+(rnd()>>>28));
       check(g,b,w,n===4?orders:orders.filter((_,j)=>j%8===0),n===4&&t<8);
     }
     // Literal square-free pairs (generated independently by greedy addition).
     function greedy(){const b=g.edges.map(()=>0),order=g.edges.map((_,i)=>i);for(let k=order.length-1;k>0;k--){let j=rnd()%(k+1);[order[k],order[j]]=[order[j],order[k]]}for(const e of order){b[e]=1;if(g.squares.some(([, ,a,c,d,f])=>b[a]&&b[c]&&b[d]&&b[f]))b[e]=0}return b}
     for(let t=0;t<16;t++){const a=greedy(),b=greedy(),delta=a.map((v,i)=>v^b[i]);check(g,delta,xs.map(i=>1+i),n===4?orders:orders.filter((_,j)=>j%10===0),false);report.graph_pairs++}
   }
   // Constant odd parity on disjoint marked direction pairs, zero elsewhere.
   const w=xs.map(i=>i+1),b=g.edges.map(([i,x])=>i%2===0&&i+1<n?(x>>(i+1)&1):0);
   const expected=xs.filter(i=>i%2===0&&i+1<n).reduce((s,i)=>s+g.W/2*Math.min(w[i],w[i+1]),0);
   assert(check(g,b,w,orders,n<=4)===expected,"matching sharp upper");
   if(n<=4)assert(exact(g,b,w)===expected,"matching sharp lower");
   report.sharp_matching_examples++;
   // All odd parity: independent direct check of the signed-degree identity for path gauges.
   const odd=g.edges.map(([i,x])=>{let s=0;for(let j=0;j<i;j++)s^=x>>j&1;return s});
   assert(g.squares.every(([, ,a,c,d,e])=>(odd[a]^odd[c]^odd[d]^odd[e])===1),"all odd");
   for(let root=0;root<g.V;root++){let d=gauge(g,odd,xs,root);let e=d.reduce((a,b)=>a+b,0);assert((2*e-n*g.W)**2<=n*g.W*g.W,"all odd density lower/upper");report.all_odd_examples++}
 }
 return report;
}
console.log(JSON.stringify(replay(),null,2));
