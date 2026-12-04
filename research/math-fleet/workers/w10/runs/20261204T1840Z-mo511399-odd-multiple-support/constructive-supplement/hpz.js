function hpzSeed(limit){
 const A=-9494304273243n,B=11224300076670688758n, roots=[-3556701,1696419,1860282];
 const mods=[47,53,59,61,67,71,73,79,83,89,97,101,103];
 const table=mods.map(p=>{let z=new Uint8Array(p),ok=new Uint8Array(p);for(let i=0;i<p;i++)z[i*i%p]=1;let a=Number((A%BigInt(p)+BigInt(p))%BigInt(p)),b=Number(B%BigInt(p));for(let i=0;i<p;i++)ok[i]=z[(i*i*i+a*i+b)%p];return ok;});
 function sq(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y}};
 const found=[];let tested=0;
 for(let [lo,hi]of [[roots[0],roots[1]],[roots[2],limit]]){
   for(let v=lo;v<=hi;v++){let good=true;for(let j=0;j<mods.length;j++){let q=v%mods[j];if(q<0)q+=mods[j];if(!table[j][q]){good=false;break;}}
     if(!good)continue;tested++;let X=BigInt(v),Y=sq(X**3n+A*X+B);if(Y!==null)found.push([String(X),String(Y)]);
   }
 }
 return {limit,tested,found};
}

function close(seed) {
 const A=-9494304273243n,B=11224300076670688758n;
 const points=new Map(seed.map(([x,y])=>[x,BigInt(y)])), stages=[];
 for(let round=0;round<8;round++){
  const list=[...points].map(([x,y])=>[BigInt(x),y]), before=points.size;
  for(let i=0;i<list.length;i++)for(let j=i;j<list.length;j++)for(let s of (i===j?[1n]:[-1n,1n])){
    const [x,y]=list[i],[u,v]=list[j];let m,n;
    if(i===j){if(y===0n)continue;m=3n*x*x+A;n=2n*y;}else{m=s*v-y;n=u-x;}
    const numerator=m*m-(x+u)*n*n,denom=n*n;
    if(numerator%denom!==0n)continue;const t=numerator/denom;
    if(points.has(t.toString()))continue;
    const yn=m*(x-t)-y*n;if(yn%n)throw Error("nonintegral y");
    const h=yn/n;if(h*h!==t**3n+A*t+B)throw Error("equation");
    points.set(t.toString(),h<0n?-h:h);
  }stages.push([before,points.size]);if(before===points.size)break;
 }
 return {stages,points:[...points].map(([x,y])=>[x,y.toString()]).sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)};
}

function enrich(seed){
 const A=-9494304273243n,B=11224300076670688758n;
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r;}return a;}
 const orig=seed.map(([x,y])=>[BigInt(x),BigInt(y)]);
 const pool=new Map(orig.map(([x,y])=>[x+"/1",[x,1n,y]])),found=new Map;
 for(let i=0;i<orig.length;i++)for(let j=i;j<orig.length;j++)for(let s of (i===j?[1n]:[1n,-1n])){
  const [x,y]=orig[i],[u,v]=orig[j];let h=(i===j?3n*x*x+A:s*v-y),k=(i===j?2n*y:u-x);if(!k)continue;
  const g=gcd(h,k);h/=g;k/=g;if(k<0n){k=-k;h=-h;}
  const d2=k*k,n=h*h-(x+u)*d2,z=h*(x*d2-n)-y*k*d2;
  const key=n+"/"+k;if(!pool.has(key))pool.set(key,[n,k,z<0n?-z:z]);
 }
 for(let [n,d,h] of pool.values()){
  if(d===1n)continue;const d2=d*d,d3=d*d2;
  for(let [u,v]of orig){const K=u*d2-n;if(!K)continue;
    for(let s of [1n,-1n]){
     const H=s*v*d3-h;if(H%K)continue;const M=H/K,nx=M*M-n-u*d2;
     if(nx%d2)continue;const X=nx/d2;if(pool.has(X+"/1")||found.has(X+""))continue;
     const ny=M*(u-X)-s*v*d;if(ny%d)throw Error("y nonintegral");const y=ny/d;
     if(y*y!==X**3n+A*X+B)throw Error("cube");
     found.set(X+"",[String(X),String(y<0n?-y:y)]);
    }
  }
 }
 return {pooled:[...pool.values()].map(r=>r.map(String)),newIntegral:[...found.values()]};
}

function applyPairs(pool){const pts=pool.map(R=>R.map(BigInt)),ints=new Map(pts.filter(r=>r[1]===1n).map(([x,d,y])=>[x+"",y+""])),found=[],A=-9494304273243n,B=11224300076670688758n;
for(let i=0;i<pts.length;i++){const [n,d,h]=pts[i],d2=d*d,d3=d2*d;
 for(let j=0;j<i;j++){const [u,e,v]=pts[j],e2=e*e,e3=e2*e,K=u*d2-n*e2;if(!K)continue;
  for(const s of [1n,-1n]){const H=s*v*d3-h*e3;if(H%K)continue;const M=H/K,raw=M*M-n*e2-u*d2,den=d2*e2;
    if(raw%den)continue;const X=raw/den;if(ints.has(X+""))continue;const Yraw=M*(n-X*d2)-h*e, Yden=d3*e;
    if(Yraw%Yden)throw Error("fractional ordinate");let Y=Yraw/Yden;if(Y*Y!==X**3n+A*X+B)throw Error("curve");if(Y<0n)Y=-Y;ints.set(String(X),String(Y));found.push([String(X),String(Y)]);
  }
 }
}return found;
}

function scanOrigins(pool){
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a<0n?-a:a;}function lcm(a,b){return a/gcd(a,b)*b;}
const E=[-3556701n,1696419n,1860282n],P=pool.map(([n,ds,y])=>[BigInt(n),BigInt(ds)**2n,BigInt(y)]), histogram={},best=[];
let count=0,positive=0;
for(let [n,d,y] of P){
 if(n<=E[2]*d)continue;count++;
 const D=E.map(e=>n-e*d),M=lcm(lcm(D[0],D[1]),D[2]),c=D.map(z=>M/z);
 const X=[];for(let [N,D0,H] of P){if(d%D0)continue;const z=(d/D0)*N-n;if(z>0n&&z%M===0n)X.push(z/M);}
 const nX=X.length;histogram[nX]=(histogram[nX]||0)+1;if(nX){positive++;best.push([nX,n+"",d+"",c.map(String),X.map(String)]);}
}
best.sort((a,b)=>b[0]-a[0]);return {pool:pool.length,origins:count,positive,histogram,best:best.slice(0,20)};
}

function fractional(pool,maxk=6){
const R=[-3556701n,1696419n,1860282n],span=R[2]-R[0];
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
const P=pool.map(([n,d])=>[BigInt(n),BigInt(d)**2n]).filter(([n,d])=>n>R[2]*d).sort(([n,d],[u,e])=>n*e<u*d?-1:1);
const ct=Array(maxk+1).fill(0), rep=[], rep3=[];let tau=0;
for(let i=0;i<P.length;i++){
 const [n,d]=P[i], cands=[];
 for(let j=i+1;j<P.length;j++){
 const [u,e]=P[j], delta=u*d-n*e, rawden=d*e,H=gcd(delta,rawden), z=delta/H,q=rawden/gcd(d,e);
 if(z<=span*q)continue;
 cands.push([j,z,q]);ct[2]++;
 }
 function run(I,G,D,list,depth){
  for(let t=I;t<cands.length;t++){const [j,z,q]=cands[t],g=gcd(G,z);
    if(g<=span*D||g<=span*q)continue;const l=D/gcd(D,q)*q;if(g<=span*l)continue;
    ct[depth+1]++;if(depth+1===3&&rep3.length<1000)rep3.push([i,...list,j,String(g),String(l)]);if(depth+1===maxk){if(rep.length<100)rep.push([i,...list,j,String(g),String(l)]);}
    else run(t+1,g,l,[...list,j],depth+1);
  }
 }
 if(maxk>2)for(let a=0;a<cands.length;a++){let [j,z,q]=cands[a];run(a+1,z,q,[j],2);}
}
return {positivePool:P.length,ct,samples:rep,sampleTriples:rep3};
}

function finishFilter(triples,pool){
function gcd(a,b){if(a<0n)a=-a;while(b){const c=a%b;a=b;b=c;}return a;}
const E=[-3556701n,1696419n,1860282n],span=E[2]-E[0],P=pool.map(([n,d])=>[BigInt(n),BigInt(d)**2n]).filter(([n,d])=>n>d*E[2]).sort(([n,d],[u,e])=>n*e<u*d?-1:1),cache=new Map, origins=new Map;
function divs(g){if(cache.has(g))return cache.get(g);const a=[];for(let x=1n;x*x<=g;x++)if(g%x===0n){a.push(x);if(x*x!==g)a.push(g/x);}cache.set(g,a);return a;}
for(const [i,j,k,Gs,Ds]of triples){const G=BigInt(Gs),D=BigInt(Ds),dv=divs(G);
 for(const A of dv)for(const C of dv){const delta=A-C;if(delta<=0n||delta%(span*D))continue;
  const d=delta/span,n=A+d*E[0],B=n-d*E[1];if(G%B||gcd(n,d)!==1n)continue;
  const u=A/gcd(A,B)*B,M=u/gcd(u,C)*C;
  const X=[i,j,k].map(z=>{const [N,e]=P[z];if(d%e)return null;const x=(d/e)*N-n;return x>0n&&x%M===0n?x/M:null;});
  if(X.some(v=>v===null))continue;origins.set(n+"/"+d,[String(n),String(d),[A,B,C].map(v=>String(M/v)),X.map(String)]);
 }
}
return {triples:triples.length,distinctG:cache.size,candidateOrigins:[...origins.values()]};
}
const seed=hpzSeed(40000000),ints=close(seed.found),mixed=enrich(ints.points),grand=applyPairs(mixed.pooled);
const mapped=scanOrigins(mixed.pooled),bound=fractional(mixed.pooled,6),guard=finishFilter(bound.sampleTriples,mixed.pooled);
console.log(JSON.stringify({seed:seed.found.length,seedExactTests:seed.tested,integralClosure:ints.stages,pool:mixed.pooled.length,mixedNew:mixed.newIntegral,pairNew:grand,explicitOrigins:mapped,arbitraryBounds:bound.ct,survivingDivisors:guard},null,2));
