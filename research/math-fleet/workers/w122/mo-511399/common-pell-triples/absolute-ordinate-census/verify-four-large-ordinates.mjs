import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const reference=JSON.parse(readFileSync(new URL('./four-ordinate-gap.json',import.meta.url),'utf8'));

function fourRatios(jMax,limit,cutoff=1000000,keepLo=4000000){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 function ys(x,p,q){
  const lo=p*p*x**3,hi=p*p*(x+1)**3,q2=q*q;if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi))throw Error('unsafe bound');
  let h=Math.floor(Math.cbrt(lo/q2));while(h**3*q2>lo)h--;while((h+1)**3*q2<=lo)h++;
  const out=[];for(let u=h+1;(u+1)**3*q2<hi;u++)out.push(u);return out;
 }
 function isqrt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v}}
 const j=jMax,Y=Math.floor(limit/j),uMax=Math.floor(Math.cbrt(Y*Y/6))+1;let sets=0,visits=0,interpolations=0,positive=0,integral=0,square=0;const survivors=[];
 if(Y<=cutoff)return {j,limit,cutoff,keepLo,sets,visits,interpolations,positive,integral,square,survivors};
 const spec=[];for(let k=j-1;k>=3;k--)for(let h=k-1;h>=2;h--)for(let i=h-1;i>=1;i--){let L=[j,k,h,i].reduce(lcm);if(!Number.isSafeInteger(L*L))throw Error('lcm');let w=[j,k,h,i].map(q=>BigInt((L/q)**2));spec.push({i,h,k,L:BigInt(L)**2n,w})}sets=spec.length;
 for(let x=1;x<=uMax;x++){
  const possible=Array.from({length:j},(_,q)=>q?ys(x,j,q):[]);
  for(const {i,h,k,L,w} of spec){if(!possible[k].length||!possible[h].length||!possible[i].length)continue;visits++;
   for(const b of possible[k])for(const c of possible[h])for(const d of possible[i]){if(b>=c||c>=d)continue;interpolations++;
    const A=BigInt(x),B=BigInt(b),C=BigInt(c),D=BigInt(d);
    const v=(B-A)*(C-A)*(D-A)*(C-B)*(D-B)*(D-C);
    const N=w[0]*B*C*D*(C-B)*(D-B)*(D-C)-w[1]*A*C*D*(C-A)*(D-A)*(D-C)+w[2]*A*B*D*(B-A)*(D-A)*(D-B)-w[3]*A*B*C*(B-A)*(C-A)*(C-B);
    if(N<=0n)continue;positive++;const num=L*v;if(num%N)continue;integral++;
    const sq=num/N,root=isqrt(sq);if(root*root!==sq)continue;square++;
    const gap=Number(root);if(gap<=Math.max(keepLo,j*cutoff)||gap>limit||[i,h,k,j].some(q=>gap%q))continue;
    survivors.push({gap,complements:[j,k,h,i],heights:[x,b,c,d]})
   }
  }
 }
 return {j,limit,cutoff,keepLo,sets,visits,interpolations,positive,integral,square,survivors};
}

function closeGap(lower,upper){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const last=3*upper, sp=new Uint32Array(last+1);
 for(let i=2;i<=last;i++)if(!sp[i])for(let j=i;j<=last;j+=i)if(!sp[j])sp[j]=i;
 function destinations(x,p,q){const lo=p*p*x**3,hi=p*p*(x+1)**3,q2=q*q;
   let h=Math.floor(Math.cbrt(lo/q2));while(h**3*q2>lo)h--;while((h+1)**3*q2<=lo)h++;
   const out=[];for(let u=h+1;(u+1)**3*q2<hi;u++)out.push(u);return out;
 }
 const maxX=Math.ceil(Math.cbrt(last*last/6))+1,can=Array.from({length:maxX+1},(_,x)=>[destinations(x,4,3),destinations(x,2,1),destinations(x,4,1)]);
 const good=can.map(a=>a.every(s=>s.length)),counts=[0,0,0,0,0],tests=[0,0,0],hits=[];
 for(let t=lower;t<=upper;t++){
  const y=3*t,sq=y*y,d=[1];let rem=y;
  while(rem>1){const p=sp[rem];let e=0;while(rem%p===0){e++;rem/=p}const n=d.length;for(let h=1,k=p;h<=2*e;h++,k*=p)for(let i=0;i<n;i++)d.push(d[i]*k)}
  d.sort((a,b)=>a-b);
  const target=[16*t*t,36*t*t,144*t*t];for(let i=1;i<d.length;i++){
    const A=d[i];if(A**3>=sq)break;const z=sq/A;for(let j=i+1;j<d.length;j++){
      const B=d[j];if(B*B>=z)break;if(z%B)continue;const C=z/B;counts[0]++;
      const x=gcd(gcd(A-1,B-1),C-1);if(!good[x])continue;counts[1]++;
      const a=(A-1)/x,b=(B-1)/x,c=(C-1)/x,points=[[x,y]];
      for(let k=0;k<3;k++){let hp=0;for(const h of can[x][k]){const z=(a*h+1)*(b*h+1)*(c*h+1);tests[k]++;if(!Number.isSafeInteger(z))throw Error('unsafe product');if(z===target[k]){hp=h;break}}if(!hp)break;counts[k+2]++;points.push([hp,Math.sqrt(target[k])]);if(k===2)hits.push({t,abc:[a,b,c],points})}
    }
  }
 }
 return {lower,upper,counts,tests,hits};
}

const ratio=reference.interpolation.map((row,index)=>{
  assert.equal(row.j,index+4);
  const actual=fourRatios(index+4,24000000);
  assert.deepEqual(actual,row);
  return actual;
});
assert.equal(ratio.length,20);
assert.equal(ratio.reduce((s,row)=>s+row.interpolations,0),66836354);
assert.equal(ratio.reduce((s,row)=>s+row.survivors.length,0),0);
const direct=reference.factorization.map((row,index)=>{
  const lower=333334+index*5000,upper=Math.min(416666,lower+4999);
  const actual=closeGap(lower,upper);
  assert.deepEqual(actual,row);
  return actual;
});
assert.equal(direct.length,17);
assert.equal(direct.reduce((s,row)=>s+row.counts[0],0),113909905);
assert.equal(direct.reduce((s,row)=>s+row.tests[0],0),33184);
assert(direct.every(row=>!row.hits.length));
function constantTermFraction(xs,ys){
  let top=0n,bottom=1n;
  for(let r=0;r<4;r++){
    let n=ys[r]**2n,d=1n;
    for(let m=0;m<4;m++)if(m!==r){n*=-xs[m];d*=xs[r]-xs[m]}
    top=top*d+n*bottom;bottom*=d;
  }return [top,bottom];
}
const xs=[1n,8n,12n,25n],ys=[18n,255n,455n,1326n],den=[7735n,546n,306n,105n],T=139230n;
assert(ys.every((y,r)=>y*den[r]===T&&(1n+xs[r])*(1n+2n*xs[r])*(1n+53n*xs[r])===y*y));
const [n,m]=constantTermFraction(xs,ys);
assert.equal(n,m);
const L=den.reduce((a,b)=>a*b),[p,q]=constantTermFraction(xs,den.map(e=>L/e));
assert.equal(L**2n*q,p*T*T);
console.log(JSON.stringify({j:[4,23],interpolations:66836354,directFactorizations:113909905,survivors:0,positiveControl:String(T)}));
