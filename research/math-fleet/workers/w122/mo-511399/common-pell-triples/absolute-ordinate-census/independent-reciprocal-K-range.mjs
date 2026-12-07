import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function reducedBaseRows(lLo,lHi,Kmax=10000000000,Dmin=3000000,Ymin=1000000){
  const maxL=Math.min(lHi,Math.floor(Kmax/(Dmin+2)));
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const gcdB=(a,b)=>b?gcdB(b,a%b):a;
  const lc=(a,b)=>a/gcdB(a,b)*b;
  const sp=new Uint32Array(maxL+1);
  for(let p=2;p<=maxL;p++)if(!sp[p])for(let i=p;i<=maxL;i+=p)if(!sp[i])sp[i]=p;
  const primes=Array.from({length:maxL+1},(_,i)=>{const u=[];while(i>1){const p=sp[i];u.push(p);do{i/=p}while(i%p===0)}return u});
  let rows=0,tests=0,positives=0,largest=0,rowsWithLarge=0;
  const examples=[];
  for(let l=Math.max(2,lLo);l<=maxL;l++)for(let n=1;n<l;n++){
    const v=n*l,g=gcd(l-n,v),den=v/g,num=(l-n)/g,den2=den*den;
    const kmin=n+Dmin+1,kmax=Math.floor(Kmax/l);
    const umin=Math.max(1,num*kmin-den),umax=num*kmax-den;
    if(umax<umin||umin>den2)continue;
    const low=Math.max(1,Math.ceil(den2/umax)),high=Math.floor(den2/umin);
    if(low>high)continue;
    function test(t){
      const u=den2/t;
      if((t+den)%num||(u+den)%num)return;
      const k=(u+den)/num,w=(t+den)/num;if(k<kmin||k>kmax)return;
      const D=BigInt(k-n);rows++;
      const t0=BigInt(l)*BigInt(k+w),t1=BigInt(l)*BigInt(w),t2=BigInt(w)*BigInt(l-n),scale=lc(lc(t0,t1),t2);
      const a=scale/t0,b=scale/t1,c=scale/t2;
      let count=0;
      for(let x=1n;;x++){
        const Z=(1n+a*x)*(1n+b*x)*(1n+c*x);if(Z>D*D)break;
        if(Z<=BigInt(Ymin)*BigInt(Ymin))continue;
        tests++;
        let y=BigInt(Math.round(Math.sqrt(Number(Z))));
        while(y*y>Z)y--;while((y+1n)*(y+1n)<=Z)y++;
        if(y*y!==Z||D%y)continue;count++;positives++;
        if(examples.length<3)examples.push({l,n,k,w,D:String(D),abc:[a,b,c].map(String),x:String(x),y:String(y)});
      }
      if(count)rowsWithLarge++;
      if(count>largest)largest=count;
    }
    if(high-low<=35){
      for(let t=low;t<=high;t++)if(den2%t===0)test(t);
    } else {
      let rest=den;const factors=[];
      for(const p of [...new Set([...primes[l],...primes[n]])]){
        let e=0;while(rest%p===0){rest/=p;e++}if(e)factors.push([p,e*2]);
      }
      if(rest!==1)throw Error('factor denominator');
      function divisors(i,t){if(t>high)return;if(i===factors.length){if(t>=low)test(t);return}
        const [p,e]=factors[i];for(let k=0;k<=e&&t<=high;k++,t*=p)divisors(i+1,t)}
      divisors(0,1);
    }
  }
  return {lLo,lHi,maxL,rows,tests,positives,rowsWithLarge,largest,examples};
}
const expected=JSON.parse(readFileSync(new URL('./reciprocal-K-range.json',import.meta.url),'utf8'));
let rows=0,tests=0,positives=0,largest=0;
for(let i=0;i<17;i++){
 const r=reducedBaseRows(Math.max(2,200*i+1),200*(i+1));
 assert.deepEqual(r,expected.second[i]);
 assert.equal(r.rows,expected.primary[i].counts.baserows);
 assert.equal(r.positives,expected.primary[i].counts.admissibleLargeOrdinates);
 rows+=r.rows;tests+=r.tests;positives+=r.positives;largest=Math.max(largest,r.largest);
}
assert.deepEqual([rows,tests,positives,largest],[988899,72618396,421,1]);
console.log(JSON.stringify({rows,tests,positives,largest}));
