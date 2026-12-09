function review(a,z){
const P=a.primes.map(p=>p.map(BigInt)),q=BigInt(a.q),M=2**P.length;
function gcd(x,y){x=x<0n?-x:x;y=y<0n?-y:y;while(y){let r=x%y;x=y;y=r}return x}
const norm=([x,y])=>x*x+y*y,dist=(a,b)=>norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]),key=a=>a.join(","),getType=z=>P.map(([p,u,v])=>z[0]%p===0n&&z[1]%p===0n?2:(u*z[0]+v*z[1])%p===0n?0:1);
function conflict(s,t){let e=1n,U=1n;for(let i=0;i<P.length;i++){if(s[i]===2||t[i]===2)U*=P[i][0];else if(s[i]!==t[i])e*=P[i][0]}return [e,U]}
let maxH=0n,all=[];for(let x of [a,z])for(let c of x.results){let A=c.A.map(p=>p.map(BigInt)),B=c.B.map(p=>p.map(BigInt)),labels=new Map(),typePairs=new Map(),vectors=new Map(),classes=new Map(),T=0n,g=0n,minPin=A.length,maxPin=0,eLo=0,types=[A,B].map(C=>C.map(getType));if(new Set(A.concat(B).map(key)).size!==2*c.n)throw Error("disjoint");
for(let p of A.concat(B)){if(norm(p)%q)throw Error("norm");if(norm(p)/q>T)T=norm(p)/q}
for(let i=0;i<A.length;i++){let pin=new Map();for(let j=0;j<B.length;j++){let k=dist(A[i],B[j]),[e,U]=conflict(types[0][i],types[1][j]);if(k<=0n||gcd(k,q)!==q/e||!P.slice(0,3).some(p=>k%p[0]===0n)||!P.slice(3).some(p=>k%p[0]===0n))throw Error("conflict");g=gcd(k,g);if(e<=T)eLo++;let h=k/(q/e);if(h>maxH)maxH=h;labels.set(k,(labels.get(k)||0)+1);pin.set(k,(pin.get(k)||0)+1);let s=key([k,types[0][i].join(""),types[1][j].join("")]);if(!typePairs.has(s))typePairs.set(s,{k,e,U,c:0});typePairs.get(s).c++;let dx=A[i][0]-B[j][0],dy=A[i][1]-B[j][1],d=key([dx,dy]);if(!vectors.has(d))vectors.set(d,{e,f:gcd(q,gcd(dx,dy)),c:0});vectors.get(d).c++;classes.set(e,(classes.get(e)||0)+1)}
minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,...pin.values())}
let maxType=Math.max(...types.flatMap(C=>{let m=new Map();for(let t of C)m.set(t.join(""),(m.get(t.join(""))||0)+1);return [...m.values()]}));
if(labels.size!==c.K||g!==1n||T!==BigInt(c.T)||maxType!==c.maxType||minPin!==c.minPin||eLo!==c.eLo||maxPin!==(c.maxPin??c.maxPinFiber))throw Error("replay mismatch");
all.push({n:c.n,mode:c.mode,phase:x===a?"block":"reallocated",K:labels.size,T,g,eLo,classes,labels,typePairs,vectors,maxType,minPin,maxPin});
}
let lim=Math.ceil(Math.sqrt(Number(maxH)));if(lim>20000000)throw Error("factor limit");let sieve=new Uint8Array(lim+1),pr=[];for(let i=2;i<=lim;i++)if(!sieve[i]){pr.push(i);if(i*i<=lim)for(let j=i*i;j<=lim;j+=i)sieve[j]=1}
let cache=new Map();function r2(h){if(cache.has(h))return cache.get(h);let m=Number(h),v=4;if(!Number.isSafeInteger(m))throw Error("r2 range");for(let p of pr){if(p*p>m)break;if(m%p!==0)continue;let k=0;do{m/=p;k++}while(m%p===0);if(p%4===3&&k%2){v=0;break}if(p%4===1)v*=k+1}if(m>1){if(m%4===3)v=0;if(m%4===1)v*=2}cache.set(h,v);return v}
function cap(c,a,e,T){let n=BigInt(c),v=BigInt(a),x=n*e-v*(e+4n*T);return x<=0n||x*x<=16n*v*v*e*T}
let stats=[];for(let t of all){let global=0,typed=0,vector=0;for(let [k,c] of t.labels){let e=q/gcd(q,k),h=k/(q/e);if(!cap(c,M*r2(h),e,t.T))throw Error("global");global++}for(let {k,e,U,c} of t.typePairs.values()){if(!cap(c,r2(k/(q/e)),e*U,t.T))throw Error("typed");typed++}for(let {e,f,c} of t.vectors.values()){let a=2**P.filter(p=>e*f%p[0]===0n).length;if(!cap(c,a,e,t.T))throw Error("vector");vector++}stats.push({n:t.n,mode:t.mode,phase:t.phase,K:t.K,T:String(t.T),maxType:t.maxType,minPin:t.minPin,maxPin:t.maxPin,eLo:t.eLo,global,typed,vector})}
let localChecks=0;
for(let [bp] of P){let p=Number(bp);for(let u=0;u<p;u++)for(let v=0;v<p;v++){let cnt=0;for(let x=0;x<p;x++)if(((x-u)*(-v))%p===0)cnt++;for(let y=1;y<p;y++)if(((-u)*(y-v))%p===0)cnt++;let expected=u===0&&v===0?2*p-1:u===0||v===0?p:2;if(cnt!==expected)throw Error("local");localChecks++}}
let allocationChecks=0;let H=20000,R=Math.floor(Math.sqrt(H)),r2all=new Int32Array(H+1);for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let k=x*x+y*y;if(k>0&&k<=H)r2all[k]++}
for(let ps of [[5,13],[5,13,17],[5,41],[101,109]]){let q=ps.reduce((a,b)=>a*b,1),s=new Int32Array(H+1);for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let k=x*x+y*y;if(!k||k>H)continue;let f=ps.filter(p=>x%p===0&&y%p===0).length,e=ps.filter(p=>k%p!==0).length;s[k]+=2**(f+e)}
for(let k=1;k<=H;k++){let h=k/ps.filter(p=>k%p===0).reduce((a,b)=>a*b,1);if(s[k]!==2**ps.length*r2all[h])throw Error("weighted identity");allocationChecks++}}
return {stats,localChecks,allocationChecks,totalPairs:stats.reduce((s,r)=>s+r.n*r.n,0),globalChecks:stats.reduce((s,r)=>s+r.global,0),typedChecks:stats.reduce((s,r)=>s+r.typed,0),vectorChecks:stats.reduce((s,r)=>s+r.vector,0),factorCache:cache.size,maxH:String(maxH)};
}
const fs=require('fs');
const get=f=>JSON.parse(fs.readFileSync(__dirname+'/'+f,'utf8'));
console.log(JSON.stringify(review(get('paired-block-search.json'),get('palette-reallocation.json')),null,2));
