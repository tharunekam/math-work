// Exact BigInt primitive parity-switched conjugate triangle masks.
// Run with node parity-triangles.js.
const assert=(b,m)=>{if(!b)throw Error(m)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-c,b-d];
const norm=([a,b])=>a*a+b*b;
const dist=(a,b)=>norm(sub(a,b));
const scale=(a,x)=>[a[0]*x,a[1]*x];
const prod=a=>a.reduce((x,y)=>x*y,1n);
const choose2=m=>BigInt(m)*(BigInt(m)-1n)/2n;
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
function prime(p){if(p<2)return false;for(let x=2;x*x<=p;x++)if(p%x===0)return false;return true}
function block(start,len){let a=[];for(let p=start+(1-start%4+4)%4;a.length<len;p+=4)if(prime(p))a.push(p);return a}
function gauss(p){assert(p%4===1&&prime(p),"split prime");for(let x=1;x*x<p;x++){let y=Math.round(Math.sqrt(p-x*x));if(x*x+y*y===p)return[BigInt(x),BigInt(y)]}throw Error("sum of squares")}
function setup(groups){
 const ps=groups.flat(), P=prod(ps.map(BigInt));
 assert(new Set(ps).size===ps.length,"disjoint primes");
 return {groups,ps,P,blocks:groups.map(g=>{let q=prod(g.map(BigInt)),z=g.map(gauss).reduce(mul,[1n,0n]);assert(norm(z)===q,"norm");return {q,u:scale(z,P/q),v:scale([z[0],-z[1]],P/q)}})};
}
function build(ctx,phases){
 let words=[{z:[0n,0n],tag:[],par:0}],center=[0n,0n];
 for(let j=0;j<ctx.blocks.length;j++){
  let {u,v}=ctx.blocks[j];v=mul(v,units[phases[j]]);
  center=add(center,add(u,v));
  words=words.flatMap(w=>[[0n,0n],u,v].map((a,t)=>({z:add(w.z,a),tag:[...w.tag,t],par:w.par^(t!==0?1:0)})));
 }
 const k=phases.length,remove=k%2?Array(k).fill(1).join(""):[2,2,...Array(k-2).fill(0)].join("");
 words=words.filter(w=>w.tag.join("")!==remove);
 const A=words.filter(w=>w.par===0),B=words.filter(w=>w.par===1),n=(3**k-1)/2;
 assert(A.length===n&&B.length===n&&new Set(words.map(w=>w.z.join(","))).size===2*n,"balanced distinct");
 const radius9=words.reduce((r,w)=>{let s=norm(sub(scale(w.z,3n),center));return s>r?s:r},0n);
 return {A,B,words,n,radius9};
}
function palette(A,B){let s=new Set();for(const a of A)for(const b of B)s.add(dist(a.z,b.z));return s.size}
function full(ctx,phases){
 const {A,B,words,n,radius9}=build(ctx,phases),k=phases.length,ps=ctx.ps.map(BigInt),P=ctx.P;
 const hist=new Map(),profiles=new Set(),vectors=new Set();let G=0n,blockChecks=0,primeChecks=0,minHit=k,maxHit=0;
 const D=A.map(a=>B.map(b=>{
  let h=sub(a.z,b.z),s=norm(h);assert(s>0n,"disjoint");hist.set(s,(hist.get(s)||0)+1);G=gcd(G,s);vectors.add(h.join(","));vectors.add(scale(h,-1n).join(","));
  let mask="",hits=0,radial=0;
  for(let j=0;j<k;j++){
   let x=a.tag[j],y=b.tag[j],same=x===y,rad=!same&&(x===0||y===0);
   if(rad)radial++;
   let hit=same||rad;if(hit)hits++;mask+=hit?"1":"0";let q=ctx.blocks[j].q;
   if(same)assert(h[0]%q===0n&&h[1]%q===0n&&s%(q*q)===0n,"identical block");
   if(rad)assert(s%q===0n,"radial block");
   for(let p0 of ctx.groups[j]){
    let p=BigInt(p0);assert((s%p===0n)===hit,"hit profile");
    if(rad)assert(h[0]%p!==0n||h[1]%p!==0n,"primitive radial");
    primeChecks++;
   }
   blockChecks++;
  }
  assert(radial%2===1&&hits>0,"mixed cover");profiles.add(mask);minHit=Math.min(minHit,hits);maxHit=Math.max(maxHit,hits);return s;
 }));
 assert(G===1n,"primitive complete spectrum");
 const upper=(7n**BigInt(k)-(k%2?-1n:1n))/2n;
 assert(BigInt(vectors.size)<=upper&&BigInt(vectors.size)>=upper-2n*BigInt(n),"actual vector interval");
 function verify(X,Y,mat){
  let pairs=new Map(),E=0,maxFiber=0;
  for(let a=0;a<X.length;a++){
   let f=new Map();for(let b=0;b<Y.length;b++){let t=mat[a][b];if(!f.has(t))f.set(t,[]);f.get(t).push(b)}
   for(let ids of f.values()){
    let m=ids.length;E+=m*(m-1)/2;maxFiber=Math.max(maxFiber,m);
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){let key=ids[i]*n+ids[j];if(!pairs.has(key))pairs.set(key,[]);pairs.get(key).push(a)}
   }
  }
  let repeats=0,secantChecks=0,productChecks=0,positiveI=0,maxM=0,parameterChecks=0;
  for(const [key,pins] of pairs){
   let b=Y[Math.floor(key/n)].z,c=Y[key%n].z,h=sub(c,b),g=gcd(...h),u=[h[0]/g,h[1]/g],I=1n,J=1n,M=pins.length;
   maxM=Math.max(maxM,M);
   let cs=[];
   for(let p of ps){
    let congr=h[0]%p===0n&&h[1]%p===0n;
    if(congr){J*=p;if(pins.some(a=>{let w=sub(X[a].z,b);return norm(w)%p===0n&&(w[0]%p!==0n||w[1]%p!==0n)}))I*=p}
    if(M>=2){let Cq=0n;for(let i=0;i<M;i++)for(let j=i+1;j<M;j++){let w=sub(X[pins[i]].z,X[pins[j]].z);if(w[0]%p===0n&&w[1]%p===0n)Cq++;}cs.push([p,Cq])}
   }
   if(I>1n)positiveI++;
   assert(g%J===0n&&norm(u)%I===0n&&norm(h)%(J*J*I)===0n,"secant divisibility");secantChecks++;
   if(M<2)continue;
   repeats++;
   let a0=X[pins[0]].z,ts=pins.map(i=>{let w=sub(X[i].z,a0),t=u[0]?w[1]/u[0]:-w[0]/u[1];assert(w[0]===-t*u[1]&&w[1]===t*u[0],"primitive parameter");return t});
   for(let [p,Cq] of cs){let count=0n;for(let i=0;i<M;i++)for(let j=i+1;j<M;j++)if((ts[i]-ts[j])%p===0n)count++;assert(count===Cq,"actual parameter congruence");parameterChecks++}
   let C=choose2(M),rhs=9n**C * I**C;for(let [p,Cq] of cs)rhs*=p**(2n*Cq);
   assert((4n*radius9)**C>=rhs,"actual bisector product");productChecks++;
  }
  return {E,maxFiber,maxM,repeats,secantChecks,positiveI,productChecks,parameterChecks};
 }
 const S=verify(A,B,D),T=verify(B,A,B.map((_,j)=>D.map(row=>row[j])));
 let gridA=[],gridB=[],w=Math.ceil(Math.sqrt(2*n));for(let y=0;y<w;y++)for(let x=0;x<w;x++)((x+y)%2?gridB:gridA).push({z:[BigInt(x),BigInt(y)]});
 return {phases,n,edges:n*n,K:hist.size,V:vectors.size,vectorUpper:String(upper),gcd:String(G),radius9:String(radius9),subperiod:radius9<9n*P*P,profileCount:profiles.size,minHit,maxHit,blockChecks,primeChecks,A:S,B:T,lexK:palette(words.slice(0,n),words.slice(n)),gridK:palette(gridA.slice(0,n),gridB.slice(0,n))};
}
function trialPhases(k){
 if(k<=4){let a=[[]];for(let i=0;i<k;i++)a=a.flatMap(w=>[0,1,2,3].map(t=>[...w,t]));return a}
 let a=[Array(k).fill(0),Array(k).fill(1),Array(k).fill(2),Array(k).fill(3)],seed=123456789;
 for(let i=0;i<20;i++){let p=[];for(let j=0;j<k;j++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;p.push((seed>>>24)%4)}a.push(p)}
 return [...new Map(a.map(p=>[p.join(""),p])).values()];
}
const single=[5,13,17,29,37,41];
const sep=[5,101,1009,10009,100009,1000009].map(p=>block(p,1));
const grouped=[101,1009,10009,100009,1000009].map(p=>block(p,2));
const specs=[];
for(let k=2;k<=6;k++)specs.push({name:"consecutive",groups:single.slice(0,k).map(p=>[p])});
for(let k=3;k<=6;k++)specs.push({name:"separated",groups:sep.slice(0,k)});
for(let k=3;k<=5;k++)specs.push({name:"separated-pairs",groups:grouped.slice(0,k)});
const results=specs.map(({name,groups})=>{
 let ctx=setup(groups),k=groups.length,zero=Array(k).fill(0),base=full(ctx,zero),cap=BigInt(base.radius9),best=base.K,bestphase=zero,eligible=0,trials=0,totalEdges=0;
 for(const phases of trialPhases(k)){
  let z=build(ctx,phases);trials++;if(z.radius9>cap)continue;eligible++;let K=palette(z.A,z.B);totalEdges+=z.n*z.n;
  if(K<best){best=K;bestphase=phases}
 }
 let chosen=full(ctx,bestphase);assert(chosen.K===best&&BigInt(chosen.radius9)<=cap,"best readback");
 return {name,groups,P:String(ctx.P),weightedMass:ctx.ps.reduce((s,p)=>s+Math.log(p)/p,0),trials,eligible,searchEdges:totalEdges,base,chosen};
});
if(typeof console!=="undefined")console.log(JSON.stringify(results,null,2));
