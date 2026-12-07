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
function checkSets(data) {
 const n=120,P=cyclo(n).map(BigInt),degree=P.length-1,units=Array.from({length:n},(_,k)=>k).filter(k=>gcd(k,n)===1);
 const zero=()=>Array(degree).fill(0n), one=zero(); one[0]=1n;
 const plus=(a,b)=>a.map((v,i)=>v+b[i]), minus=(a,b)=>a.map((v,i)=>v-b[i]);
 function reduce(v) {
   for(let j=v.length-degree-1;j>=0;j--)if(v[j+degree]){
     const t=v[j+degree];for(let k=0;k<=degree;k++)v[j+k]-=t*P[k];
   }
   return v.slice(0,degree);
 }
 function times(a,b){const v=Array(2*degree-1).fill(0n);
   for(let i=0;i<degree;i++)if(a[i])for(let j=0;j<degree;j++)if(b[j])v[i+j]+=a[i]*b[j];
   return reduce(v);
 }
 const basis=Array.from({length:n},(_,k)=>{const a=Array(Math.max(k+1,degree)).fill(0n);a[k]=1n;return reduce(a)});
 function auto(a,h){const v=zero();for(let i=0;i<degree;i++)if(a[i]){
   const w=basis[(i*h)%n]; for(let j=0;j<degree;j++)if(w[j])v[j]+=a[i]*w[j];
 }return v;}
 const gg=(a,b)=>b?gg(b,a%b):a<0n?-a:a;
 function normFraction(A,k) {
   if(k===0n)throw Error('zero denominator');
   const g=A.reduce((a,x)=>gg(a,x),k);const s=k<0n?-g:g;
   return {v:A.map(a=>a/s),d:k/s};
 }
 const quot=(a,b)=>{let c=one;for(const h of units)if(h!==1)c=times(c,auto(b,h));
   const N=times(b,c); if(N.slice(1).some(x=>x))throw Error('nonrational norm');
   return normFraction(times(a,c),N[0]);
 };
 const diff=(a,b)=>normFraction(a.v.map((x,i)=>x*b.d-b.v[i]*a.d),a.d*b.d);
 const rec=a=>quot(one.map(x=>x*a.d),a.v);
 const sq=a=>normFraction(times(a.v,auto(a.v,119)),a.d*a.d);
 const key=a=>a.v.join(',')+'/'+a.d, integral=a=>a.d===1n;
 const t=basis[20];const pts=[{v:zero(),d:1n},{v:one,d:1n},{v:t,d:1n}];
 for(const [N,i,j] of data.survivors){const x=basis[i*n/N],y=basis[j*n/N];
    pts.push(quot(minus(t,y),minus(minus(one,x),y)));
 }
 const grid=pts.map((p,i)=>pts.slice(0,i).map(q=>{
   const dx=diff(p,q);return {compatible:integral(rec(dx)),sq:key(sq(dx))};
 }));
 let pairs=0;for(let i=3;i<pts.length;i++)for(let j=0;j<i;j++){
   if(j<3&&!grid[i][j].compatible)throw Error('candidate does not have integral reciprocal spoke');
   if(j>=3&&grid[i][j].compatible)pairs++;
 }
 const counts={},minimum={},witness={},rareHistogram={};let total=0;
 function visit(C,tail){const m=C.length;total++;counts[m]=(counts[m]||0)+1;
   const freq=new Map();for(let i=0;i<m;i++)for(let j=0;j<i;j++){
      const d=grid[C[i]][C[j]].sq;freq.set(d,(freq.get(d)||0)+1);
   }
   const r=[...freq.values()].filter(k=>k<=m).length, id=m+':'+r;
   rareHistogram[id]=(rareHistogram[id]||0)+1;
   if(minimum[m]===undefined||r<minimum[m]){minimum[m]=r;witness[m]=C.slice();}
   for(let i=0;i<tail.length;i++){const q=tail[i];
     visit(C.concat(q),tail.slice(i+1).filter(k=>grid[k][q].compatible));}
 }
 visit([0,1,2],pts.slice(3).map((_,i)=>i+3));
 return {cyclotomicOrder:n,degree,extraVertices:pts.length-3,possiblePairs:(pts.length-3)*(pts.length-4)/2,
  compatiblePairs:pairs,configs:total,sizeProfile:counts,minRareBySize:minimum,exampleIndices:witness,rareHistogram};
}
const receipt=JSON.parse(await (await import("node:fs/promises")).readFile(new URL("receipt.json",import.meta.url),"utf-8"));
console.log(JSON.stringify(checkSets(receipt),null,2));
