const replay = function replay(){
const assert=(x,m)=>{if(!x)throw Error(m)},N=2**26,M=256,mod=x=>(x%N+N)%N;let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const val=x=>{assert(x>0,"zero");let k=0;while(x%2===0){x/=2;k++}return k},norm=(a,b)=>a*a+a*b+2*b*b,canon=(a,b)=>a<0||a===0&&b<0?[-a,-b].join(","):[a,b].join(",");
let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,nearTerminalLabels:0,potentialVectorPairs:0,actualWedges:0,doubleChordChecks:0,strictBudgetImprovements:0,scalarCertificates:0,vectorCertificates:0,allGradeDirectionCertificates:0,unionCertificates:0,newBeyondScalar:0,failures:0},residual=[];
function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=[],L=new Map,G=new Map,counts=new Map;let amin=Infinity,bmin=Infinity,K=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[j][0]-A[i][0],b=A[j][1]-A[i][1],D=norm(a,b),dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=val(dx),rr=val(dy);assert(l+rr===val(D),"norm");assert(l+8<=26,"precision");amin=Math.min(amin,l);bmin=Math.min(bmin,rr);K=Math.max(K,l+rr);E.push({a,b,D,l,rr,dx,i,j});const h=canon(a,b);counts.set(h,(counts.get(h)||0)+1);S.normChecks++}
K-=amin+bmin;let unit=0;
for(const {a,b,D,l,rr,dx,i,j} of E){const k=l+rr-amin-bmin,u=D/2**(l+rr),s=l-amin;if(!L.has(D))L.set(D,{k,u,m:0,T:new Set,V:new Map,adj:Array.from({length:n},()=>[])});const z=L.get(D);z.m++;z.T.add(M*s+dx/2**l%M);z.T.add(M*s+mod(-dx)/2**l%M);z.V.set(a+","+b,[a,b]);z.V.set(-a+","+-b,[-a,-b]);z.adj[i].push(j);z.adj[j].push(i);if(!G.has(k))G.set(k,new Map);G.get(k).set(D,u);if(k===0)unit=Math.max(unit,D)}
assert(unit>0&&L.get(unit).m<=n,"unit");let c0=false,c1=false,c2=false;
for(const [D,z] of L){const {k,u,m,adj}=z;if(D!==unit&&z.V.size<=2){assert(m<=n,"direction");c2=true}if(k<=0||k<K-1)continue;S.nearTerminalLabels++;let P=new Set,T=[...z.T].sort((a,b)=>a-b);
for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){const aa=Math.floor(T[i]/M),bb=Math.floor(T[j]/M),x=T[i]%M,y=T[j]%M,delta=bb-aa;if(delta<=0)continue;const pow=delta>=8?0:2**delta;for(const [W,w] of (G.get(k-delta)||new Map)){if(W<=4*D&&(w*x*y-u*(2*pow*x*y-pow*pow*y*y-x*x))%M===0)P.add(W)}}
let B=0;for(const W of P){const w=L.get(W).m,C=4*D-W;B+=w+(P.has(C)?Math.min(w,L.get(C).m):0)}
const V=[...z.V.values()],H=new Map;for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){const [a,b]=V[i],[c,d]=V[j],W=norm(a-c,b-d);if(!P.has(W))continue;const h=canon(a-c,b-d),g=canon(a+c,b+d);if(!counts.has(h))continue;S.potentialVectorPairs++;assert(norm(a+c,b+d)+W===4*D,"complement");if(H.has(h))assert(H.get(h)===g,"unique complement");H.set(h,g)}
let Bv=0;for(const [h,g] of H){const w=counts.get(h);Bv+=w;if(g!=="0,0"&&H.has(g)){assert(H.get(g)===h,"involutive direction");Bv+=Math.min(w,counts.get(g))}}
let wedges=0;const centers=new Map;for(let t=0;t<n;t++)for(let i=0;i<adj[t].length;i++)for(let j=i+1;j<adj[t].length;j++){const a=adj[t][i],b=adj[t][j],h=canon(A[a][0]-A[b][0],A[a][1]-A[b][1]);assert(H.has(h),"coverage");wedges++;S.actualWedges++;const edge=Math.min(a,b)+","+Math.max(a,b);if(!centers.has(edge))centers.set(edge,[]);centers.get(edge).push(t)}
for(const [e,C] of centers){assert(C.length<=2,"at most two");if(C.length===2){const [a,b]=e.split(",").map(Number),[c,d]=C,h=canon(A[a][0]-A[b][0],A[a][1]-A[b][1]),g=canon(A[c][0]-A[d][0],A[c][1]-A[d][1]);assert(H.get(h)===g&&H.get(g)===h,"physical double chord");S.doubleChordChecks++}}
assert(wedges<=Bv&&Bv<=B,"capacity");if(Bv<B)S.strictBudgetImprovements++;if(B<=n+3)c0=true;if(Bv<=n+3){assert(m<=n,"rarity");c1=true}}
if(c0)S.scalarCertificates++;if(c1)S.vectorCertificates++;if(c2)S.allGradeDirectionCertificates++;if(c0||c1||c2){S.unionCertificates++;if(!c0)S.newBeyondScalar++;assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare")}else residual.push(A);S.configurations++}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}return {...S,residual};
};
console.log(JSON.stringify(replay(),null,2));
