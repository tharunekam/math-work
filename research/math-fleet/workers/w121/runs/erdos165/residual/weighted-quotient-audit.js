// Run with node. Direct independent-set enumeration in each constructed blow-up.
function audit(){
const stats={graphs:0,triangleFreeQuotients:0,punctureLevels:0,exactRanks:0,coverChecks:0,unitTransversalChecks:0,strictImprovements:0};
const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c};
const bit=x=>31-Math.clz32(x&-x);
function graph(n,edges){let adj=Array(n).fill(0);for(let [i,j] of edges){adj[i]|=1<<j;adj[j]|=1<<i}return adj}
function tf(adj){for(let i=0;i<adj.length;i++)for(let j=i+1;j<adj.length;j++)if((adj[i]>>j&1)&&(adj[i]&adj[j]))return false;return true}
function ranks(adj){let d=new Uint8Array(1<<adj.length);for(let m=1;m<d.length;m++){let v=bit(m),rest=m&~(1<<v);d[m]=Math.max(d[rest],1+d[rest&~adj[v]])}return d}
function independent(adj,m){for(let s=m;s;s&=s-1)if(adj[bit(s)]&m)return false;return true}
function *partitions(m,blocks=[]){if(!m){yield blocks;return}let b=m&-m;for(let i=0;i<blocks.length;i++){let p=blocks.slice();p[i]|=b;yield*partitions(m^b,p)}yield*partitions(m^b,[...blocks,b])}
function *weights(r,i=0,w=[]){if(i===r.length){yield w;return}for(let k=0;k<=r[i];k++)yield*weights(r,i+1,[...w,k])}
function check(adj,S,blocks,collect=false){
 let n=adj.length,full=(1<<n)-1,E=full^S,d=ranks(adj),a=d[full],ext=d[E];if(ext===a)return null;
 let nb=blocks.length,fib=[...blocks];for(let v=0;v<n;v++)if(E>>v&1)fib.push(1<<v);
 let Q=Array(fib.length).fill(0);for(let i=0;i<fib.length;i++)for(let j=i+1;j<fib.length;j++){let e=false;for(let x=fib[i];x;x&=x-1)if(adj[bit(x)]&fib[j]){e=true;break}if(e){Q[i]|=1<<j;Q[j]|=1<<i}}
 if(!tf(Q))return null;stats.triangleFreeQuotients++;
 let r=blocks.map(b=>d[b]),R=r.reduce((a,b)=>a+b,0),js=[];for(let J=0;J<1<<nb;J++){if(!independent(Q,J))continue;let permitted=E,rs=0;for(let i=0;i<nb;i++)if(J>>i&1){rs+=r[i];for(let x=blocks[i];x;x&=x-1)permitted&=~adj[bit(x)]}
 let q=d[permitted];if(q+rs>a)throw Error("lift");js.push({J,q,rs})}
 let best=Array(a-ext+1).fill(-1),rankChecks=0;
 for(let w of weights(r)){
  let f=[];for(let i=0;i<fib.length;i++)for(let z=0;z<(i<nb?w[i]:1);z++)f.push(i);
  let aug=Array(f.length).fill(0);for(let i=0;i<f.length;i++)for(let j=i+1;j<f.length;j++)if(Q[f[i]]>>f[j]&1){aug[i]|=1<<j;aug[j]|=1<<i}
  if(!tf(aug))throw Error("triangle");
  let exact=0;for(let m=0;m<1<<f.length;m++)if(pc(m)>exact&&independent(aug,m))exact=pc(m);
  const sumJ=(J,vals)=>vals.reduce((s,v,i)=>s+((J>>i&1)?v:0),0);
  let formula=Math.max(...js.map(({J,q})=>q+sumJ(J,w)));
  if(exact!==formula)throw Error("rank");
  stats.exactRanks++;rankChecks++;
  for(let t=1;t<=a-ext;t++){
   let A=a-t,loss=r.map((v,i)=>v-w[i]);let feasible=js.every(({J,q,rs})=>sumJ(J,loss)>=Math.max(0,q+rs-A));
   if(feasible!==(exact<=A))throw Error("cover");
   stats.coverChecks++;
   if(feasible)best[t]=Math.max(best[t],w.reduce((x,y)=>x+y,0))
  }
 }
 for(let t=1;t<=a-ext;t++){stats.punctureLevels++;let old=r.reduce((s,v)=>s+Math.max(0,v-t),0);if(best[t]<old)throw Error("old");if(best[t]>old)stats.strictImprovements++}
 let tight=js.filter(({q,rs})=>q+rs===a).map(({J})=>J),tau=nb;for(let T=0;T<1<<nb;T++)if(tight.every(J=>J&T))tau=Math.min(tau,pc(T));if(best[1]!==R-tau)throw Error("tau");stats.unitTransversalChecks++;
 return collect?{a,ext,r,R,tau,tight,best:best.slice(1),uniform:r.reduce((s,v)=>s+Math.max(0,v-1),0),rankChecks}:null
}
for(let n=0;n<=5;n++){let pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);for(let em=0;em<1<<pairs.length;em++){let adj=graph(n,pairs.filter((_,i)=>em>>i&1));if(!tf(adj))continue;stats.graphs++;for(let S=1;S<1<<n;S++)for(let B of partitions(S))check(adj,S,B)}}
let cycle=graph(10,Array.from({length:10},(_,i)=>[i,(i+1)%10])),S=1|(1<<5),c10=check(cycle,S,[S],true),cr=ranks(cycle);
if(c10.a!==5||c10.ext!==4||c10.best[0]!==2||c10.uniform!==1||cr[1023^1]!==5||cr[1023^(1<<5)]!==5)throw Error("C10");
let shared=check(graph(6,[[0,1],[2,3],[4,5]]),15,[3,12],true);if(shared.tau!==1||shared.best[0]!==1||shared.uniform!==0)throw Error("sharing");
return {...stats,scope:"All labeled triangle-free graphs through five vertices, every puncture partition with triangle-free full quotient; additional C10 and three-edge examples.",c10,shared,passed:true}
}
console.log(JSON.stringify(audit(),null,2));
