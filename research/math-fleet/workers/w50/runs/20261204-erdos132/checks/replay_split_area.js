const replay = function replay(){
const assert=(x,m)=>{if(!x)throw Error(m)},N=2**26,M=256,mod=x=>(x%N+N)%N;let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const val=x=>{assert(x>0,"zero");let k=0;while(x%2===0){x/=2;k++}return k},norm=(a,b)=>a*a+a*b+2*b*b;
const isSquare=x=>{if(x<0||!Number.isSafeInteger(x))return false;const z=Math.floor(Math.sqrt(x));return z*z===x};
let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,labels:0,paletteTests:0,removedBySquare:0,removedByVector:0,actualWedges:0,oldCertificates:0,squareCertificates:0,vectorCertificates:0,unionCertificates:0,remaining:0,failures:0};const cache=new Map;
function vectors(D){if(cache.has(D))return cache.get(D);const out=[];for(let b=-Math.floor(Math.sqrt(4*D/7));b<=Math.floor(Math.sqrt(4*D/7));b++){const q=4*D-7*b*b;if(!isSquare(q))continue;const s=Math.sqrt(q);for(const h of new Set([s,-s]))if((h-b)%2===0){const a=(h-b)/2;assert(norm(a,b)===D,"vector");out.push([a,b])}}cache.set(D,out);return out}
function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=[],L=new Map,G=new Map;let amin=Infinity,bmin=Infinity,K=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[j][0]-A[i][0],b=A[j][1]-A[i][1],D=norm(a,b),dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=val(dx),rr=val(dy);assert(l+rr===val(D),"norm");assert(l+8<=26,"precision");amin=Math.min(amin,l);bmin=Math.min(bmin,rr);K=Math.max(K,l+rr);E.push({D,l,rr,dx,i,j});S.normChecks++}
K-=amin+bmin;let unit=0;
for(const {D,l,rr,dx,i,j} of E){const k=l+rr-amin-bmin,u=D/2**(l+rr),a=l-amin;if(!L.has(D))L.set(D,{k,u,m:0,T:new Set,adj:Array.from({length:n},()=>[])});const z=L.get(D);z.m++;z.T.add(M*a+dx/2**l%M);z.T.add(M*a+mod(-dx)/2**l%M);z.adj[i].push(j);z.adj[j].push(i);if(!G.has(k))G.set(k,new Map);G.get(k).set(D,u);if(k===0)unit=Math.max(unit,D)}
assert(unit>0&&L.get(unit).m<=n,"unit");
const cap=(D,P)=>{let B=0;for(const W of P){const w=L.get(W).m,C=4*D-W;B+=w+(P.has(C)?Math.min(w,L.get(C).m):0)}return B};
let c0=false,c1=false,c2=false;
for(const [D,z] of L){const {k,u,m,adj}=z;if(k<=0||k<K-1)continue;S.labels++;let P=new Set,T=[...z.T].sort((a,b)=>a-b);
for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){const aa=Math.floor(T[i]/M),bb=Math.floor(T[j]/M),x=T[i]%M,y=T[j]%M,delta=bb-aa;if(delta<=0)continue;const pow=delta>=8?0:2**delta;for(const [W,w] of (G.get(k-delta)||new Map)){if(W<=4*D&&(w*x*y-u*(2*pow*x*y-pow*pow*y*y-x*x))%M===0)P.add(W)}}
const P1=new Set;for(const W of P){S.paletteTests++;const q=W*(4*D-W);assert(Number.isSafeInteger(q),"safe");if(q%7===0&&isSquare(q/7))P1.add(W);else S.removedBySquare++}
const V=vectors(D).map(([a,b])=>{const x=mod(a+b*root);if(x===0)return null;const l=val(x);return {a,b,t:M*(l-amin)+x/2**l%M}}).filter(v=>v&&z.T.has(v.t));
const VP=new Set;for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){const W=norm(V[i].a-V[j].a,V[i].b-V[j].b);if(P1.has(W))VP.add(W)}
S.removedByVector+=P1.size-VP.size;let wedges=0;for(let h=0;h<n;h++)for(let i=0;i<adj[h].length;i++)for(let j=i+1;j<adj[h].length;j++){const a=A[adj[h][i]][0]-A[adj[h][j]][0],b=A[adj[h][i]][1]-A[adj[h][j]][1],W=norm(a,b);assert(P.has(W)&&P1.has(W)&&VP.has(W),"wedge coverage");wedges++;S.actualWedges++}
const b0=cap(D,P),b1=cap(D,P1),b2=cap(D,VP);assert(wedges<=b2&&b2<=b1&&b1<=b0,"budget");if(b0<=n+3)c0=true;if(b1<=n+3)c1=true;if(b2<=n+3)c2=true;if(b2<=n+3)assert(m<=n,"rare")}
if(c0)S.oldCertificates++;if(c1)S.squareCertificates++;if(c2){S.vectorCertificates++;assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare")}if(c0||c1||c2)S.unionCertificates++;else S.remaining++;S.configurations++}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}return S;
};
console.log(JSON.stringify(replay(),null,2));
