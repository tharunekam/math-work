const gcd = (a,b) => b ? gcd(b,a%b) : a;
const lcm = (a,b) => a/gcd(a,b)*b;
const mod = (a,n) => (a%n+n)%n;
const phi = n => Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1).length;
const primes = n => {const out=[]; for(let p=2;p*p<=n;p++) if(n%p===0){
  out.push(p); while(n%p===0)n/=p} if(n>1)out.push(n);return out};
const S=10n**30n, Z=1000000000;
function atanInv(v) {
  const a=BigInt(v); let P=a,sum=0n;
  for(let k=0;k<50;k++) {sum+=BigInt(1-2*(k%2))*S/(BigInt(2*k+1)*P); P*=a*a}
  return sum;
}
const pi=16n*atanInv(5)-4n*atanInv(239);
const cosCache=new Map();
function cosine(a,n) {
  a=mod(a,n);a=Math.min(a,n-a);
  const g=gcd(n,a);a/=g;n/=g; const key=a+'/'+n;
  if(cosCache.has(key))return cosCache.get(key);
  const X=2n*BigInt(a)*pi/BigInt(n);let term=S,total=S;
  for(let k=1;k<=32;k++){term=term*X*X/(S*S*BigInt(2*k*(2*k-1)));total+=k%2?-term:term}
  const val=Number(total*BigInt(Z)/S);cosCache.set(key,val);return val;
}
function codes(k,z,v,t,n) {
  const x=k==='x'?z:v, y=k==='y'?z:k==='x'?v:v+z;
  return [[-1,x,-1,t+y,1,y-x],[-1,x-t,-1,y,1,y-x],[-1,x,-1,y,1,y-x-t]];
}
function est(c,n) {return Z+2*(c[0]*cosine(c[1],n)+c[2]*cosine(c[3],n)+c[4]*cosine(c[5],n))}
function baseRows() {const R=new Map();
 // phi(k)>=sqrt(k/2): for each prime power p^a, phi(p^a)^2/p^a >=1
 // except p^a=2, where it equals 1/2. Thus phi(k)<=14 implies k<=392.
 for(let n=1;n<=392;n++){if(phi(n)>14)continue;
  const f=lcm(n,6);for(let j=0;j<n;j++){if(gcd(j,n)!==1)continue;
  for(const [k,offs] of [['x',[0,1]],['y',[0,-1]],['w',[0,1]]]) for(const off of offs){
    const z=mod(j*f/n+off*f/6,f), order=f/gcd(z,f), ff=lcm(order,6), i=z*ff/f;
    if(k==='x'&&6*i===5*ff||k==='y'&&6*i===ff||k==='w'&&3*i===ff)continue;
    const key=[k,i,ff].join(':');R.set(key,{k,i,f:ff});
  }}}
 return [...R.values()];
}
function certifyArc(row) {
 const {k,i,f}=row,M=720,L=lcm(f,M), grid=L/M;
 const seen=new Set();
 for(let a=1;a<=f;a++) if(gcd(a,f)===1) {
   const z=mod(a*i*L/f,L),t=mod(a*L/6,L), key=z+':'+t;
   if(seen.has(key))continue;seen.add(key);let run=0;
   for(let s=0;s<M+90;s++) {
     const cs=codes(k,z,s*grid,t,L);
     // Center distance to any point of the cell <= pi/720; Lipschitz bound 4.
     // 1/40 > 4*pi/720+12e-9, using pi<4.
     const lt=cs.some(c=>est(c,L)<-Z/40);
     run=lt?run+1:0;
     if(run===90)return {a,cell:mod(s-89,M),span:90,grid:M};
   }
 }
 throw Error('missing forbidden arc '+JSON.stringify(row));
}
function relAllowed(r,f) {const P=primes(r).filter(p=>f%p);
 // r * product (p-1)/(2p) <= 8
 return r*P.reduce((a,p)=>a*(p-1),1)<=8*P.reduce((a,p)=>2*a*p,1);
}
function primitiveTag(k,n){const d=n/gcd(n,mod(k,n)), ps=primes(d);
  if(d===1)return 0;return ps.length===1?d:-1;}
const PH=new Map();
function cyclo(n){if(PH.has(n))return PH.get(n);
 let p=Array(n+1).fill(0);p[n]=1;p[0]=-1;
 for(let v=1;v<n;v++)if(n%v===0){const q=cyclo(v),out=Array(p.length-q.length+1).fill(0);
   for(let j=out.length-1;j>=0;j--){const c=p[j+q.length-1];out[j]=c;
   if(c)for(let i=0;i<q.length;i++)p[j+i]-=c*q[i]}
   if(p.some(x=>x!==0))throw Error('inexact cyclotomic division');p=out;}
 PH.set(n,p);return p;
}
function isZero(c,n){ const P=Array(n).fill(0);P[0]=1;
 for(let i=0;i<6;i+=2){P[mod(c[i+1],n)]+=c[i];P[mod(-c[i+1],n)]+=c[i]}
 const q=cyclo(n); for(let j=P.length-q.length;j>=0;j--){const z=P[j+q.length-1];if(z)for(let i=0;i<q.length;i++)P[j+i]-=q[i]*z}
 if(!P.every(Number.isSafeInteger))throw Error('integer overflow'); return P.every(x=>x===0);
}
function census() {
 const rows=baseRows(), arcs=rows.map(certifyArc);
 const batches=new Map();
 for(let q=0;q<rows.length;q++){const {k,i,f}=rows[q];for(let r=1;r<=35;r++)if(relAllowed(r,f)){
   const n=f*r;
   if(!batches.has(n))batches.set(n,[]);batches.get(n).push({k,i:i*r,f});
 }}
 let generated=0, filtered=0, tagged=0, near=0,exactZeros=0, tested=0;
 const survivors=[], counts={}, byN=[];
 for(const [n,batch] of [...batches].sort((x,y)=>x[0]-y[0])){
   const tags=Array.from({length:n},(_,q)=>primitiveTag(q,n));
   const cc=Array.from({length:n},(_,q)=>cosine(q,n)), cs=q=>cc[mod(q,n)];
   const units=Array.from({length:n},(_,q)=>q).filter(q=>gcd(q,n)===1);
   const seen=new Set();
   function visit(x,y){
     generated++;const id=x*n+y;if(seen.has(id))return;seen.add(id);
     if(gcd(gcd(x,y),n/6)!==1)return;filtered++;
     const ts=[tags[mod(x+n/6,n)],tags[mod(y-n/6,n)],tags[mod(y-x-n/3,n)]];
     if(!ts[0]||ts[0]!==ts[1]||ts[0]!==ts[2])return;tagged++;
     let borderline;
     for(const a of units){
       const X=x*a,Y=y*a,T=n/6*a,W=Y-X;
       const EE=[Z+2*(-cs(X)-cs(Y+T)+cs(W)),Z+2*(-cs(X-T)-cs(Y)+cs(W)),
         Z+2*(-cs(X)-cs(Y)+cs(W-T))];
       tested++;
       if(EE.some(v=>v< -12))return;
       if(EE.some(v=>v<=12)) {
          const i=EE.findIndex(v=>v<=12);
          borderline=codes('x',X,Y,T,n)[i];
       }
     }
     if(borderline){near++; if(!isZero(borderline,n))throw Error('nonzero borderline '+JSON.stringify([n,x,y,borderline]));exactZeros++;return}
     counts[n]=(counts[n]||0)+1;survivors.push([n,x,y]);
   }
   for(const {k,i,f} of batch)for(let v=0;v<n;v++){
     if(lcm(f,n/gcd(n,v))!==n)continue;
     if(k==='x')visit(i,v);else if(k==='y')visit(v,i);else visit(v,mod(v+i,n));
   }
   byN.push([n,seen.size]);
 }
 return {baseRestrictions:rows.length,arcRows:arcs.length,conductors:batches.size,
         maxPossibleConductor:Math.max(...batches.keys()),generated,filtered,tagged,tested,near,exactZeros,
         counts,survivors:survivors.sort((u,v)=>u[0]-v[0]||u[1]-v[1]||u[2]-v[2]),byN};
}
console.log(JSON.stringify(census(), null, 2));
