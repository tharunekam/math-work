import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {ordinateRange} from './verify-ordinate-census.mjs';

function baseRowWindow(limit,minimumGap=3000000,ordinateCutoff=1000000,lLo=2,lHi=Infinity){
 if(limit>1e10||minimumGap<1||ordinateCutoff<1)throw Error('unsupported Number interval');
 const gcd=(a,b)=>b?gcd(b,a%b):a,lg=(a,b)=>a/gcd(a,b)*b;
 const counts={lnPairs:0,divisorTests:0,baserows:0,cubicTests:0,admissibleLargeOrdinates:0};
 const successful=[],sizeHist=Array(5).fill(0);
 let minimum=null;
 const maxL=Math.min(lHi,Math.floor(limit/(minimumGap+2)));
 const small=new Uint32Array(maxL+1);
 for(let p=2;p<=maxL;p++)if(!small[p])for(let t=p;t<=maxL;t+=p)if(!small[t])small[t]=p;
 function divisorsOfSquare(l,n,lo,hi,visit){
   const factors=new Map();for(let v of [l,n])while(v>1){const p=small[v];v/=p;factors.set(p,(factors.get(p)||0)+2)}
   const entries=[...factors];function go(i,t){if(t>hi)return;if(i===entries.length){if(t>=lo)visit(t);return}const [p,e]=entries[i];for(let j=0;j<=e && t<=hi;j++,t*=p)go(i+1,t)}go(0,1);
 } 
 for(let l=lLo;l<=maxL;l++){
   if((l-1)**2*(l*l+1)<=minimumGap)continue;
   const maxK=Math.floor(limit/l);
   for(let n=1;n<l;n++){
     const s=l-n,z=n*l,zz=z*z,hiQ=s*maxK-z,loQ=s*(minimumGap+1+n)-z;
     if(hiQ<1||hiQ<loQ)continue;
     counts.lnPairs++;
     function check(p,q){
       if((p+z)%s||(q+z)%s)return;
       const k=(q+z)/s,w=(p+z)/s,K=k*l,D=k-n;
       if(D<=minimumGap||K>limit)return;
       counts.baserows++;
       if(!minimum||K<minimum.K)minimum={K,k,l,n,w,D};
       const A=BigInt(l)*BigInt(k+w),B=BigInt(l)*BigInt(w),C=BigInt(w)*BigInt(s);
       const S=lg(lg(A,B),C),a=S/A,b=S/B,c=S/C;
       if(!(0n<a&&a<b&&b<c&&gcd(gcd(a,b),c)===1n))throw Error('chart');
       const maxY=BigInt(D),yy=maxY*maxY;
       const F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x);
       if(F(1n)>yy){sizeHist[0]++;return}
       const marks=[];
       for(let t=1;t*ordinateCutoff<D;t++){if(D%t)continue;
         const y=BigInt(D/t),target=y*y;
         let lo=0n,hi=1n;
         while(F(hi)<target){hi*=2n;counts.cubicTests++}
         while(hi-lo>1n){const mid=(lo+hi)/2n;counts.cubicTests++;if(F(mid)<target)lo=mid;else hi=mid}
         counts.cubicTests++;if(F(hi)===target){marks.push([String(hi),String(y)]);counts.admissibleLargeOrdinates++}
       }
       sizeHist[Math.min(marks.length,4)]++;
       if(marks.length>=3)successful.push({K,k,l,n,w,D,abc:[a,b,c].map(String),marks});
     }
     const minP=Math.max(1,Math.ceil(zz/hiQ)),maxP=loQ>0?Math.floor(zz/loQ):zz;
     if((maxP-minP)/s>5000){divisorsOfSquare(l,n,minP,maxP,p=>{counts.divisorTests++;check(p,zz/p)});continue}
     const start=minP+(s-(minP+z)%s)%s;
     for(let p=start;p<=maxP;p+=s){counts.divisorTests++;if(zz%p===0)check(p,zz/p)}
   }
 }
 return {limit,minimumGap,ordinateCutoff,maxL,counts,minimum,sizeHist,successful};
}

function leastK(triples,m){
 function gcd(a,b){return b?gcd(b,a%b):a}const lcm=(a,b)=>a/gcd(a,b)*b;
 let result=null;
 for(const row of triples){
   const [a,b,c]=row.abc.map(BigInt),d=b-a,e=c-b,J=d*e*(c-a);
   const steps=[[0,1],...row.marks].map(([xx,yy])=>{const x=BigInt(xx),A=1n+a*x,B=1n+b*x,C=1n+c*x;return BigInt(yy)*(J/[c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].reduce(gcd))});
   function run(i,r,D,which){if(r===0){const K=a*c*c*D*D/(e*(c-a)**2n);if(K*e*(c-a)**2n!==a*c*c*D*D)throw Error('fraction');const q={abc:row.abc,marks:which.map(i=>row.marks[i]),D:String(D)};if(result===null||K<BigInt(result.K))result={m,K:String(K),realizers:[q]};else if(K===BigInt(result.K)&&!result.realizers.some(u=>JSON.stringify(u)===JSON.stringify(q)))result.realizers.push(q);return}if(row.marks.length-i<r)return;run(i+1,r,D,which);run(i+1,r-1,lcm(D,steps[i+1]),[...which,i])}run(0,m,steps[0],[]);
 }
 return result;
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const expected=read('./reciprocal-K-range.json');
const curves=read('./three-small-ordinates-fibers.json');
for(let j=0;j<17;j++){
 const row=baseRowWindow(10000000000,3000000,1000000,Math.max(2,1+200*j),200*(j+1));
 assert.deepEqual(row,expected.primary[j]);
}
for(const row of expected.small){
 const result=baseRowWindow(row.limit,row.minimumGap,row.ordinateCutoff);
 assert.deepEqual(result,row);
 assert.equal(result.counts.admissibleLargeOrdinates,0);
}
const smallCurves=curves.map(({abc,marks})=>({abc,marks:marks.filter(([,y])=>BigInt(y)<=1000000n).map(r=>r.map(Number))}));
const minima=[leastK(ordinateRange(1,4000,2).hits,2),leastK(smallCurves,3),leastK(smallCurves,4)];
assert.deepEqual(minima,expected.minima);
const five=curves.filter(r=>r.marks.length===5).map(r=>[r.abc,leastK([r],5).K]).sort((u,v)=>u[0][1]-v[0][1]);
assert.deepEqual(five,expected.five);
assert(five.every(([,K])=>BigInt(K)>10000000000n));
console.log(JSON.stringify({minima,controlledFive:five.length,baseRows:expected.primary.reduce((s,r)=>s+r.counts.baserows,0)}));
