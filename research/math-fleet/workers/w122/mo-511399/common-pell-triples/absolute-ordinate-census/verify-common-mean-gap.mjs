import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const reference=JSON.parse(readFileSync(new URL('./common-mean-gap.json',import.meta.url),'utf8'));
function commonMean(j,T,threshold=1000000,previous=24000000){
 const H=100000,R=10000000,rr=BigInt(R),M=BigInt(T),gcd=(a,b)=>b?gcd(b,a%b):a;
 const yMax=Math.floor(T/j),xMax=Math.ceil(Math.cbrt(yMax*yMax/6))+1,tr=[];
 for(let i=1;i<j;i++){let k=Math.floor(R*(j/i)**(2/3));const L=BigInt(j)**2n*rr**3n,E=BigInt(i)**2n;while(BigInt(k)**3n*E>L)k--;while(BigInt(k+1)**3n*E<=L)k++;tr[i]=k;}
 let coordinates=0,overlaps=0,interpolations=0,integral=0,square=0;const survivors=[];
 const large=BigInt(j*threshold);
 const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
 function interp(xs,qs){
  const [A,B,C,D]=xs.map(BigInt);const v=(B-A)*(C-A)*(D-A)*(C-B)*(D-B)*(D-C);
  const l=qs.reduce((a,b)=>a/gcd(a,b)*b);if(!Number.isSafeInteger(l))throw Error('weight');const L=BigInt(l)**2n;
  const w=qs.map(q=>L/(BigInt(q)**2n));
  const den=w[0]*B*C*D*(C-B)*(D-B)*(D-C)-w[1]*A*C*D*(C-A)*(D-A)*(D-C)+w[2]*A*B*D*(B-A)*(D-A)*(D-B)-w[3]*A*B*C*(B-A)*(C-A)*(C-B);
  if(den<=0n||L*v%den)return;integral++;const n=L*v/den,root=isqrt(n);if(root*root!==n)return;square++;if(root<=large||root<=BigInt(previous)||root>M||qs.some(q=>root%BigInt(q)))return;survivors.push({gap:String(root),complements:qs,heights:xs})
 }
 for(let x=1;x<=xMax;x++){
  const list=[];
  for(let i=j-1;i>=1;i--){const k=tr[i],h0=Math.floor(k*x/R),h1=Math.ceil((k+1)*(x+1)/R);
   for(let u=Math.max(h0,x+1);u<=h1;u++){
    const lo=Math.max(0,Math.floor(H*(R*u-(k+1)*x)/(k+1-R))),hi=Math.min(Math.floor(H*11/18),Math.floor(H*(R*u-k*x+Math.ceil(k/x))/(k-R)));
    if(lo>hi||i*i*u**3<=j*j*x**3)continue;
    const hi3=(u+1)**3*i*i;if(!Number.isSafeInteger(hi3))throw Error('unsafe cubic');if(hi3>=j*j*(x+1)**3)continue;
    list.push({i,u,lo,hi});coordinates++
   }
  }
  list.sort((a,b)=>a.lo-b.lo);let active=[];
  for(const cur of list){active=active.filter(z=>z.hi>=cur.lo);
   for(let a=0;a<active.length;a++){const p=active[a];if(p.i===cur.i)continue;for(let b=0;b<a;b++){const q=active[b];if(p.i===q.i||cur.i===q.i)continue;overlaps++;const z=[p,q,cur].sort((s,t)=>t.i-s.i);if(z[0].u>=z[1].u||z[1].u>=z[2].u)continue;interpolations++;interp([x,...z.map(r=>r.u)],[j,...z.map(r=>r.i)])}}
   active.push(cur);
  }
 }
 return {j,T,threshold,previous,xMax,coordinates,overlaps,interpolations,integral,square,survivors};
}
assert.equal(reference.length,96);
let coordinates=0,overlaps=0,interpolations=0,integral=0,square=0;
for(let j=4;j<100;j++){
 const r=commonMean(j,100000000);
 assert.deepEqual(r,reference[j-4]);assert.equal(r.survivors.length,0);
 coordinates+=r.coordinates;overlaps+=r.overlaps;interpolations+=r.interpolations;integral+=r.integral;square+=r.square;
}
assert.deepEqual([coordinates,overlaps,interpolations,integral,square],[32715511,15475616,14672632,6800,1178]);
console.log(JSON.stringify({coordinates,overlaps,interpolations,integral,square,survivors:0}));
