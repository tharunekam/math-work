function experiment(){
const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],key=a=>a.join(","),pos=([x,y])=>x>0n||x===0n&&y>0n,div=([x,y],[u,v])=>(x*u+y*v)%(u*u+v*v)===0n&&(y*u-x*v)%(u*u+v*v)===0n,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
function primes(s,k){let a=[];for(let p=s;a.length<k;p++){if(p%4!==1)continue;let yes=true;for(let d=2;d*d<=p;d++)if(p%d===0){yes=false;break}if(yes)a.push(p)}return a}
function gauss(p){for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")}
function audit(A,ps,q,k){let n=A.length,D=new Set(),freq=new Map(),V=new Set(),clean=0,rect=0,rectClean=0,g=0n,rad=0n;for(let i=0;i<n;i++){rad=N(A[i])>rad?N(A[i]):rad;for(let j=0;j<n;j++){const v=add(A[i],A[j]),z=N(v);D.add(z);V.add(key(v));g=gcd(g,z);freq.set(z,(freq.get(z)||0)+1);let om=new Set([Math.floor(i/k),Math.floor(j/k),k+i%k,k+j%k]);if(ps.every((p,t)=>(z%BigInt(p)!==0n)===om.has(t)))clean++}}
for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){let x=add(A[i*k+j],A[u*k+v]),y=add(A[i*k+v],A[u*k+j]);if(key(x)===key(y)){rect++;if(ps.every((p,t)=>(N(x)%BigInt(p)!==0n)===[i,u,k+j,k+v].includes(t)))rectClean++}}
return {n,K:D.size,V:V.size,gcd:String(g),radius:String(rad),cleanEdges:clean,rect,rectClean,maxOrderedMultiplicity:Math.max(...freq.values()),missingAtLeastTwo:[...D].every(z=>ps.filter(p=>z%BigInt(p)!==0n).length>=2),smallCap:4n*rad*BigInt(Math.max(...ps))<q}}
let out=[];
for(let k of [5,8,10])for(let scale of [1,2]){
const ps=primes(5,k).concat(primes(1000,k)),gs=ps.map(gauss),q=ps.reduce((a,p)=>a*BigInt(p),1n),n=k*k;
const factors=Array.from({length:n},(_,i)=>gs.reduce((a,b,t)=>t===Math.floor(i/k)||t===k+i%k?a:mul(a,b),[1n,0n]));
const nearest=factors.map(h=>[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]].map(t=>mul(h,t)).filter(pos).sort((a,b)=>key(a).localeCompare(key(b)))[0]);
let A=nearest.map(a=>a.slice()); A[0]=A[0].map(x=>x*BigInt(scale));let z=mul(A[n-1],[1n,1n]);A[n-1]=pos(z)?z:z.map(x=>-x);let cap=A.reduce((a,b)=>N(b)>a?N(b):a,0n);
let frozen=new Set([0,n-1]);let pools=factors.map((h,i)=>{let p=[];let m=Math.floor(Math.sqrt(Number(cap/N(h))));for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++){let a=mul(h,[BigInt(x),BigInt(y)]);if(pos(a)&&N(a)<=cap&&!div(a,gs[Math.floor(i/k)])&&!div(a,gs[k+i%k]))p.push(a)}p.sort((a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b)));return p});
let psets=pools.map(p=>new Set(p.map(key)));let base=A.map(a=>a.slice()),freq=new Map();
function incr(z,v){let c=(freq.get(z)||0)+v;if(c===0)freq.delete(z);else freq.set(z,c)}
for(let i=0;i<n;i++)for(let j=i;j<n;j++)incr(N(add(A[i],A[j])),1);
let changes=0,rectMoves=0,trials=0;
function oldRemove(i){for(let j=0;j<n;j++)incr(N(add(A[i],A[j])),-1)}
function newAdd(i,x){for(let j=0;j<n;j++)incr(N(add(x,i===j?x:A[j])),1)}
for(let round=0;round<3;round++){
for(let i=0;i<n;i++)if(!frozen.has(i)){
let old=A[i],best=old,bestK=freq.size;oldRemove(i);
for(let cand of pools[i].slice(0,48)){trials++;newAdd(i,cand);if(freq.size<bestK){bestK=freq.size;best=cand}for(let j=0;j<n;j++)incr(N(add(cand,i===j?cand:A[j])),-1)}
newAdd(i,best);A[i]=best;if(key(old)!==key(best))changes++;
}
for(let i=0;i<n;i++)if(!frozen.has(i)){
let ri=Math.floor(i/k),ci=i%k,old=A[i],best=old,bestK=freq.size;oldRemove(i);
let seen=new Set();
for(let u=0;u<k;u++)if(u!==ri)for(let v=0;v<k;v++)if(v!==ci){let cand=sub(add(A[ri*k+v],A[u*k+ci]),A[u*k+v]),s=key(cand);if(seen.has(s)||!psets[i].has(s))continue;seen.add(s);trials++;newAdd(i,cand);if(freq.size<bestK){bestK=freq.size;best=cand}for(let j=0;j<n;j++)incr(N(add(cand,i===j?cand:A[j])),-1)}
newAdd(i,best);A[i]=best;if(key(old)!==key(best))rectMoves++;
}}
let a=audit(A,ps,q,k),c=audit(base,ps,q,k);if(a.K!==freq.size||a.radius!==c.radius||a.gcd!=="1"||c.gcd!=="1")throw Error(JSON.stringify({a,c}));
out.push({k,scale,ps,q:String(q),mass:ps.reduce((a,p)=>a+Math.log(p)/p,0),trials,changes,rectMoves,poolSizes:pools.map(p=>p.length),base:c,best:a,control:base.map(a=>a.map(String)),A:A.map(a=>a.map(String))});
}
return out
}
console.log(JSON.stringify(experiment(),null,2));
