// Research only: exact rational harmonic bounds on translated norm-congruence masks.
function stress(){
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
const N=([x,y])=>x*x+y*y, D=(a,b)=>N([a[0]-b[0],a[1]-b[1]]);
const divisors=ps=>ps.reduce((ds,p)=>[...ds,...ds.map(d=>d*p)],[1n]);
const sqrt=n=>{if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)/2n;if(b>=a)return a;a=b}};
const rat=(a,b)=>{const g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d);
const H=[[0n,1n]];function harmonic(k){for(let j=H.length;j<=k;j++)H.push(add(H[j-1],[1n,BigInt(j)]));return H[k]}
let results=[];
for(const [primeList,r] of [[[],4],[[5,13],30],[[5,13,17],85]]){
 const ps=primeList.map(BigInt),q=ps.reduce((a,b)=>a*b,1n),ds=divisors(ps),C=[[],[]];
 for(let i=-r;i<=r;i++)for(let j=-r;j<=r;j++){const p=[BigInt(i),BigInt(j)];if(N(p)%q===0n)C[(i+j+2*r)%2].push(p)}
 const full=a=>gcd(q,gcd(...a));
 const shift=[q*10000000000n,-q*17000000000n],shifted=C.map(A=>A.map(p=>[p[0]+shift[0],p[1]+shift[1]]));
 const diam=A=>{let d=0n;for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){const v=D(A[i],A[j]);if(v>d)d=v}return d};
 const cache=new Map();
 function bound(Z,d,D2){
  const key=[Z,d,D2].join(",");if(cache.has(key))return cache.get(key);
  let sum=[0n,1n],zps=ps.filter(p=>Z%p===0n);
  for(const F of divisors(zps)){
   const L=sqrt(F*D2/q);
   sum=add(sum,mul([F,1n],mul(harmonic(Number(L)),add([1n,1n],harmonic(Number(L/d))))));
  }
  const v=mul([16n*D2*(1n<<BigInt(zps.length)),q*d*d],sum);cache.set(key,v);return v;
 }
 function run(S,cut){
  const A=S[0],B=cut?S[1].filter(p=>p[0]>=shift[0]):S[1],P=new Set();let spec=0n;
  for(const a of A)for(const b of B){const t=D(a,b);if(!t)throw Error('overlap');P.add(t);spec=gcd(spec,t)}
  let pairs=0,sharedChecks=0,totalBoundChecks=0,positiveBoundChecks=0,groups=0,spanActive=0,nontriv=0,origin=0,maxU=0n;
  for(const [pins,opp] of [[A,B],[B,A]]){
   const D2=diam(opp);for(const a of pins){
    if(N(a)===0n)origin++;const U=N(a)/q;if(U>maxU)maxU=U;
    const Z=full(a),rows=new Map(),gmap=new Map(),counts=new Map(ds.map(d=>[d,0n]));
    for(const b of opp){if(N(b)%q||N(a)%q)throw Error('congruence');const t=D(a,b);if(!rows.has(t))rows.set(t,[]);rows.get(t).push(b)}
    for(const row of rows.values())for(let j=0;j<row.length;j++)for(let k=0;k<row.length;k++){
     if(j===k)continue;pairs++;const b=row[j],c=row[k],dx=b[0]-c[0],dy=b[1]-c[1],g=gcd(dx,dy),v=[dx/g,dy/g],M=N(v),h=a[0]*v[0]+a[1]*v[1];
     let E=1n,F=1n,G=1n,cap=1n;for(const p of ps){if(h%p){G*=p;cap*=2n}else if(M%p){F*=p}else E*=p}
     if(E*F*G!==q||Z%F||g%G||M%E||g*g*M>D2)throw Error('partition');if(G>1n)nontriv++;
     for(const d of ds)if(full(b)%d===0n&&full(c)%d===0n){if(g%d||gcd(d,G)!==1n)throw Error('full');counts.set(d,counts.get(d)+1n);sharedChecks++;const key=[v[0],v[1],g,d].join(',');if(!gmap.has(key))gmap.set(key,{num:0n,cap,d,G,M});gmap.get(key).num++}
    }
    for(const {num,cap,d,G,M} of gmap.values()){groups++;if(num>cap){spanActive++;if((num-cap)**2n*d*d*G*G*M>cap*cap*D2)throw Error('span')}}
    for(const d of ds){totalBoundChecks++;const num=counts.get(d),[numBound,denBound]=bound(Z,d,D2);if(num)positiveBoundChecks++;if(num*denBound>numBound)throw Error('energy bound')}
   }
  }
  return {sizes:[A.length,B.length],K:P.size,spectrum_gcd:String(spec),mixedPairs:A.length*B.length,pairs,sharedChecks,totalBoundChecks,positiveBoundChecks,groups,spanActive,nontriv,origin,maxU:String(maxU),diameters:[String(diam(A)),String(diam(B))]};
 }
 const original=run(C,false),far=run(shifted,false),sub=run(shifted,true);
 for(const k of Object.keys(original))if(!['maxU','origin'].includes(k)&&JSON.stringify(original[k])!==JSON.stringify(far[k]))throw Error('translation invariant '+k)
 results.push({q:String(q),r,original,far,sub});
}
return results;
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(stress(),null,2));
