function powerFibers(){
const N=([x,y])=>x*x+y*y,M=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],C=([x,y])=>[x,-y],A=([x,y],[u,v])=>[x+u,y+v],neg=([x,y])=>[-x,-y],rot=([x,y])=>[-y,x],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function pow(a,n){let b=[1n,0n];for(let i=0;i<n;i++)b=M(b,a);return b}
function modpow(a,k,n){let r=1n;a%=n;while(k){if(k&1n)r=r*a%n;a=a*a%n;k>>=1n}return r}
function prime(n){if(n>=2n**64n)throw Error("outside deterministic MR range");if(n<2n)return false;
for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}
let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}
for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%n===0n)continue;let v=modpow(a,d,n);if(v===1n||v===n-1n)continue;let ok=false;for(let j=1;j<s;j++){v=v*v%n;if(v===n-1n){ok=true;break}}if(!ok)return false}return true}
function sqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const b=(a+n/a)/2n;if(b>=a)return a;a=b}}
const out=[];
for(const [u,v,Ks] of [[1,2,[3,5,8]],[3,2,[3,5,6]],[-1,8,[2,3,4]]])for(const k of Ks){
 const gamma=[BigInt(u),BigInt(v)],D=N(gamma),eta=[1n,2n*D],z0=A(gamma,neg(rot(C(gamma)))),label=N(z0)*N(eta)**BigInt(k);
 const cs=[],seen=new Set();
 for(let j=0;j<=k;j++){
  const z=M(z0,M(pow(eta,j),pow(C(eta),k-j))),a=M(A(gamma,neg(z)),gamma);
  if(a.some(x=>x%D!==0n)||N(z)!==label)throw Error("congruence");
  const c=a.map(x=>x/D);if(c[0]%2n!==0n||c[1]%2n===0n)throw Error("parity");
  if(N(A(gamma,neg(M(C(gamma),c))))!==label)throw Error("fiber");
  if(!seen.has(String(neg(c)))){seen.add(String(c));cs.push(c)}
 }
 if(cs.length<k)throw Error("antipodal budget");
 const R2=cs.reduce((r,c)=>N(c)>r?N(c):r,1n),buf=[];
 let a=2n*(sqrt(R2)/2n+1n);
 for(let i=0;i<10000&&buf.length<4;i++,a+=2n)if(prime(a*a+1n))buf.push([a,1n]);
 if(buf.length!==4)throw Error("bounded prime search exhausted");
 for(const g of [1,2,3,4]){
  const words=[];for(let mask=0;mask<2**g;mask++){let w=[1n,0n];for(let j=0;j<g;j++)w=M(w,mask&(1<<j)?C(buf[j]):buf[j]);words.push(w)}
  const Q=D*N(words[0]),results=[];
  for(const control of [false,true]){
   const P=[],idx=[];
   for(const w of words){
    const pin=M(w,gamma),tag=M(w,C(gamma));idx.push(P.length);P.push(pin,neg(pin));
    for(let c of cs){if(control)c=C(c);const p=neg(rot(M(tag,c)));P.push(p,neg(p))}
   }
   const n=P.length,L=2*(cs.length+1),S=new Set(P.map(String));if(S.size!==n||P.some(p=>S.has(String(rot(p)))))throw Error("disjoint");
   const pal=new Set(),first=new Map(),wordLabels=new Map(),mat=[];
   let G=0n,predicates=0;
   for(let i=0;i<n;i++){
    const row=[];
    for(let j=0;j<n;j++){
     const d=N(A(P[i],neg(rot(P[j]))));pal.add(d);G=gcd(G,d);row.push(d);
     if(i===0){
      const mask=Math.floor(j/L);
      for(let b=0;b<g;b++){if((d%N(buf[b])===0n)===Boolean(mask&(1<<b)))throw Error("buffer support");predicates++}
      if(!wordLabels.has(mask))wordLabels.set(mask,new Map());
      let F=wordLabels.get(mask);F.set(d,(F.get(d)||0)+1);
     }
    }mat.push(row);
   }
   for(const [mask,F] of wordLabels)if(mask!==0)for(const [d,m] of F){if(m>4||first.has(d))throw Error("capacity");first.set(d,m)}
   let witnesses=0;
   for(const i of idx){const row=mat[i];if(cs.every((_,j)=>row[i+2+2*j]===label*N(words[0])))witnesses++}
   if(!control&&witnesses!==words.length)throw Error("witness");
   if(4*pal.size*2**g<n*(2**g-1))throw Error("linear lower bound");
   results.push({n,K:pal.size,gcd:String(G),subperiod:R2<Q,firstNonzeroWordLabels:first.size,witnesses,predicates,edges:n*n});
  }
  out.push({gamma:[u,v],k,m:cs.length,g,D:String(D),R2:String(R2),Q:String(Q),label:String(label),buffers:buf.slice(0,g).map(b=>b.map(String)),cs:cs.map(c=>c.map(String)),constructed:results[0],control:results[1]});
 }
}
return out;
}
console.log(JSON.stringify(powerFibers(),null,2));
