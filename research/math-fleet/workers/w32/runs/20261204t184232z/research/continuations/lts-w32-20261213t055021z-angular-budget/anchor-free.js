// Exact complete difference-vector search and selected mixed-edge replay.
function search(){
const assert=(x,s)=>{if(!x)throw Error(s)};
const N=z=>z[0]*z[0]+z[1]*z[1],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],key=z=>z.join(","),conj=z=>[z[0],-z[1]];
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]],blocks=[[[5,4],[7,2],[6,5],[8,3]],[[28,15],[23,22],[30,11],[32,3]],[[913,408],[991,134],[1000,9],[999,46]]];
const inc=(m,k)=>m.set(k,(m.get(k)||0)+1),c2=x=>x*(x-1)/2;
function words(b,choices){let W=[[]];for(let j=0;j<b;j++)W=W.flatMap(x=>choices.map(y=>[...x,y]));return W}
const masks=w=>w.reduce((s,x,j)=>x<0?s:s|(1<<(4*j+x)),0);
const cases=[[1,3,1],[2,3,1],[2,3,2],[3,3,1]];
let results=[];
for(const [bc,h,w] of cases){
 let pool=blocks.slice(0,bc).flat().map(z=>z.map(BigInt)),ps=pool.map(N),P=ps.reduce((a,b)=>a*b,1n),U=[];for(let x=1;x<=h;x++)for(let y=0;y<w;y++)U.push([BigInt(x),BigInt(y)]);
 for(let p of ps){for(let d=2n;d*d<=p;d++)assert(p%d!==0n,"prime");assert(p>4n*BigInt(h*h+(w-1)*(w-1)),"small multiplier")}
 assert(new Set(ps.map(String)).size===ps.length,"distinct");
 const g=mask=>pool.reduce((a,b,i)=>mul(a,(mask>>i)&1?conj(b):b),[1n,0n]);
 const G=words(bc,[0,1,2,3]).map(masks),A=G.flatMap(s=>U.map(u=>({z:mul(g(s),mul([2n,0n],u)),s,u}))),n=A.length;
 assert(new Set(A.map(a=>key(a.z))).size===n,"unique A");
 const shifts=words(bc,[-1,0,1,2,3]).filter(t=>t.includes(-1)&&t.filter(x=>x>=0).length<=1).map(masks);
 if(bc===3){for(let x=0;x<4;x++)for(let y=0;y<4;y++)shifts.push(masks([x,y,-1]));}
 let rows=[],best=[];
 for(let rot of [0,1]){
   let R=A.map(a=>mul(a.z,units[rot])),D=new Map();
   for(let a of A)for(let b of R){let d=sub(a.z,b);D.set(key(d),d)}
   for(let tau of shifts)for(let shift=0;shift<4;shift++){
     const t=mul(g(tau),units[shift]),L=new Set();
     for(let d of D.values())L.add(String(N(sub(d,t))));
     assert(!L.has("0"),"positive");
     rows.push({rot,tau,shift,K:L.size,D:D.size})
   }
   let own=rows.filter(x=>x.rot===rot).sort((a,b)=>a.K-b.K||a.tau-b.tau||a.shift-b.shift);
   for(let rec of [own[0],own.find(x=>x.tau===0)])if(!best.some(x=>x.rot===rec.rot&&x.tau===rec.tau&&x.shift===rec.shift))best.push(rec);
 }
 function detail(rec){
 let t=mul(g(rec.tau),units[rec.shift]),B=A.map(a=>({z:add(mul(a.z,units[rec.rot]),t),s:a.s,u:a.u}));
 assert(new Set([...A,...B].map(a=>key(a.z))).size===2*n,"disjoint");
 let labels=new Set(),div=0n,cover=0,primeChecks=0,actualCrossTag=0,actualSameTag=0,maxProfileWords=0,profileChecks=0,stats=[];
 for(let [C,D,rev] of [[A,B,false],[B,A,true]]){
 let E=0,T=0,maxFiber=0,minPin=n,mp=new Map();
 for(let i=0;i<n;i++){
 let F=new Map(),prof=new Map();
 for(let j=0;j<n;j++){
  let L=N(sub(C[i].z,D[j].z)),str=String(L);labels.add(str);div=gcd(div,L);
  if(!rev){for(let b=0;b<bc;b++){let eligible=0;for(let l=4*b;l<4*b+4;l++)if(!((C[i].s|D[j].s|rec.tau)&(1<<l))){assert(L%ps[l]===0n,"block coverage");eligible++;primeChecks++}assert(eligible>0,"each block");cover+=eligible}}
  let code=0;for(let l=0;l<ps.length;l++)if(L%ps[l]===0n)code|=1<<l;
  if(!prof.has(code))prof.set(code,new Set());prof.get(code).add(D[j].s);
  if(!F.has(str))F.set(str,[]);F.get(str).push(j)
 }
 minPin=Math.min(minPin,F.size);for(let q of prof.values()){maxProfileWords=Math.max(maxProfileWords,q.size);profileChecks++}
 for(let q of F.values()){
  maxFiber=Math.max(maxFiber,q.length);E+=c2(q.length);
  for(let j=0;j<q.length;j++)for(let k=j+1;k<q.length;k++){
    if(D[q[j]].s===D[q[k]].s)actualSameTag++;else actualCrossTag++;
    inc(mp,q[j]+","+q[k])
  }
 }
 }
 let maxPins=0;for(let q of mp.values()){T+=c2(q);maxPins=Math.max(maxPins,q)}
 stats.push({E,T,maxFiber,maxPins,minPin})
 }
 assert(labels.size===rec.K,"complete palette");assert(div===1n,"primitive");
 let R2=0n;for(let a of [...A,...B])if(N(a.z)>R2)R2=N(a.z);assert(R2<P*P,"subperiod");
 let nearMask=0;for(let b=0;b<bc;b++){let x=(rec.tau>>(4*b))&15;nearMask|=(x||1)<<(4*b)}
 let anchors=[];
 for(let a of A.filter(a=>a.s===nearMask)){
  let C=sub(a.z,t),D=1n,badProduct=1n,cap=1,by=[];
  for(let l=0;l<ps.length;l++)if((a.s^rec.tau)&(1<<l))D*=ps[l];
  for(let b=0;b<bc;b++){let bad=0;for(let l=4*b;l<4*b+4;l++)if(!((a.s|rec.tau)&(1<<l))&&C[0]%ps[l]===0n&&C[1]%ps[l]===0n){bad++;badProduct*=ps[l]}cap*=1+bad;by.push(bad)}
  assert(N(C)%(P/D*badProduct)===0n,"bad prime content budget");
  let F=new Map();
  for(let b of B){let L=String(N(sub(a.z,b.z)));if(!F.has(L))F.set(L,new Set());let z=F.get(L);assert(!z.has(b.s),"within-word injectivity");z.add(b.s)}
  assert([...F.values()].every(z=>z.size<=cap),"nearest anchor capacity");assert(F.size*cap>=n,"anchor bound");
  anchors.push({u:a.u.map(String),bad:by,badProduct:String(badProduct),mismatch:String(D),cap,K:F.size})
 }
 return {...rec,n,R2:String(R2),G:String(div),cover,primeChecks,actualCrossTag,actualSameTag,maxProfileWords,profileChecks,stats,anchors}
 }
 results.push({blocks:blocks.slice(0,bc),primes:ps.map(String),P:String(P),h,w,n,proposals:rows.length,evaluatedUniqueVectors:rows.reduce((s,x)=>s+x.D,0),rows,selected:best.map(detail)})
}
return results;
}
console.log(JSON.stringify(search(),null,2));
