const replay = function(){
const assert=(x,m)=>{if(!x)throw Error(m)}, N=2**22,mod=x=>(x%N+N)%N;
let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const val=x=>{assert(x>0,"zero valuation");let k=0;while(x%2===0){x/=2;k++}return k};
let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,nearTerminalLabels:0,actualStarTriples:0,tagTriangles:0,gramCandidateTriples:0,gramCompatibleTriangles:0,strictDegreeImprovements:0,oldNearTerminalCertificates:0,newNearTerminalCertificates:0,additionalNearTerminalCertificates:0,failures:0};
const gram=(d,u,v,w)=>{S.gramCandidateTriples++;const [D,U,V,W]=[d,u,v,w].map(BigInt);return D*(2n*(U*V+U*W+V*W)-U*U-V*V-W*W)===U*V*W};
const compatible=(a,b,c,ok)=>ok(a,b)&&ok(b,c)&&ok(a,c);
function bound(A,ok,tri){let best=0;function rec(B,C){best=Math.max(best,C.length);while(B.length&&C.length+B.length>best){const x=B[0];B=B.slice(1);if(C.some(y=>!ok(x,y)))continue;let pass=true;for(let i=0;i<C.length&&pass;i++)for(let j=i+1;j<C.length;j++)if(!tri(x,C[i],C[j])){pass=false;break}if(pass)rec(B.filter(y=>ok(x,y)),[...C,x])}}rec(A,[]);return best}
function run(A){
const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=Array.from({length:n},()=>Array(n)),L=new Map,G=new Map;
let amin=Infinity,bmin=Infinity,K=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=val(dx),r=val(dy);assert(l+r===val(d),"norm");amin=Math.min(amin,l);bmin=Math.min(bmin,r);K=Math.max(K,l+r);E[i][j]={d,l,r,dx};E[j][i]={d,l,r,dx:mod(-dx)};S.normChecks++}
K-=amin+bmin;let unit=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const e=E[i][j],k=e.l+e.r-amin-bmin,u=e.d/2**(e.l+e.r)%8;for(const f of [e,E[j][i]]){f.k=k;f.u=u;f.a=e.l-amin;f.tag=8*f.a+f.dx/2**f.l%8}if(!L.has(e.d))L.set(e.d,{k,u,tags:new Set,m:0,stars:new Map});const z=L.get(e.d);z.m++;for(const [x,y] of [[i,j],[j,i]]){z.tags.add(E[x][y].tag);if(!z.stars.has(x))z.stars.set(x,[]);z.stars.get(x).push(y)}const key=8*k+u;if(!G.has(key))G.set(key,new Set);G.get(key).add(e.d);if(k===0)unit=Math.max(unit,e.d)}
assert(unit>0&&L.get(unit).m<=n,"unit");let oldCert=false,newCert=false;
for(const [D,z] of L){const {k,u,tags,m}=z;if(k<=0||k<K-1)continue;S.nearTerminalLabels++;
const T=[...tags].sort((a,b)=>a-b), P=new Map, H=new Map;
const pair=(a,b)=>{if(a>b)[a,b]=[b,a];let key=a+","+b;if(P.has(key))return P.get(key);let aa=Math.floor(a/8),bb=Math.floor(b/8),x=a%8,y=b%8,ans=[];if(aa!==bb){const grade=k-(bb-aa),w=(8-u*x*y%8)%8;ans=[...(G.get(8*grade+w)||[])].filter(d=>d<=4*D)}P.set(key,ans);return ans};
const ok=(a,b)=>pair(a,b).length>0;
const tri=(a,b,c)=>{let t=[a,b,c].sort((x,y)=>x-y),key=t.join(",");if(H.has(key))return H.get(key);let yes=false;const [x,y,z]=t;if(compatible(x,y,z,ok)){S.tagTriangles++;outer:for(const U of pair(x,y))for(const V of pair(y,z))for(const W of pair(x,z))if(gram(D,U,V,W)){yes=true;break outer}if(yes)S.gramCompatibleTriangles++}H.set(key,yes);return yes};
const old=bound(T,ok,()=>true),better=bound(T,ok,tri);assert(better<=old,"monotonic");
if(better<old)S.strictDegreeImprovements++;
assert(2*m<=n*better,"degree aggregate");
if(old<=2)oldCert=true;if(better<=2){assert(m<=n,"rare");newCert=true}
for(const [i,ns] of z.stars){assert(ns.length<=better,"star bound");let splits=new Set(ns.map(j=>E[i][j].a));assert(splits.size===ns.length,"terminal matching");for(let h=0;h<ns.length;h++)for(let j=h+1;j<ns.length;j++)for(let t=j+1;t<ns.length;t++){let a=ns[h],b=ns[j],c=ns[t];assert(gram(D,E[a][b].d,E[b][c].d,E[a][c].d),"actual Gram");assert(tri(E[i][a].tag,E[i][b].tag,E[i][c].tag),"actual triple");S.actualStarTriples++}}
}
if(oldCert)S.oldNearTerminalCertificates++;if(newCert){S.newNearTerminalCertificates++;assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare");if(!oldCert)S.additionalNearTerminalCertificates++}S.configurations++;
}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}return S;
};
console.log(JSON.stringify(replay(),null,2));
