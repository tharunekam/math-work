import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
import {ordinateRange} from './verify-ordinate-census.mjs';

function reciprocalVolume(upper,nLo,nHi,lower=1,gap=3000000,cutoff=1000000,required=3) {
 const primes=[],isComposite=new Uint8Array(upper+1);for(let i=2;i<=upper;i++)if(!isComposite[i]){primes.push(i);if(i*i<=upper)for(let j=i*i;j<=upper;j+=i)isComposite[j]=1}
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 function factor(n){const f=[];for(const p of primes){if(p*p>n)break;if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f}
 function divisors(f,square,lo,hi,visit){function product(j,v){if(v>hi)return;if(j===f.length){if(v>=lo)visit(v);return}const [p,e]=f[j];for(let i=0;i<=(square?2:1)*e&&v<=hi;i++,v*=p)product(j+1,v)}product(0,1)}
 let rows=0,divisible=0,eligible=0,tests=0,positive=0,largest=0;const controls=[];
 for(let n=nLo;n<=Math.min(nHi,Math.floor(Math.sqrt(upper)));n++)for(let w=Math.max(n+1,Math.ceil(lower/n));w*n<=upper;w++){
   const V=n*w,s=w-n,N=V*V;const minQ=s*(gap+1)-n*n;if(N<minQ)continue;
   const hi=minQ<=1?N:Math.floor(N/minQ),first=s-V%s;if(first>hi)continue;
   function tryP(P){if((P+V)%s!==0||N%P!==0)return;const Q=N/P;if((Q+V)%s!==0)return;const k=(Q+V)/s,l=(P+V)/s,D=k-n;
     if(D<=gap)throw Error('gap');rows++;
     const ys=[];divisors(factor(D),false,cutoff+1,D,y=>ys.push(y));if(ys.length<required)return;divisible++;
     const U=BigInt(l)*(BigInt(k)+BigInt(w)),B=BigInt(l)*BigInt(w),C=BigInt(w)*BigInt(l-n),S=lcm(lcm(U,B),C),a=S/U,b=S/B,c=S/C;
     const F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x);
     if(F(1n)>BigInt(D)**2n)return;eligible++;let hits=0;
     for(const yy of ys){const y=BigInt(yy),target=y*y,num=target/(a*b*c);let x=BigInt(Math.round(Math.cbrt(Number(num))));while(x*x*x>num)x--;while((x+1n)**3n<=num)x++;tests++;
        if(x>0n&&F(x)===target){hits++;if(controls.length<10)controls.push({V,k,l,n,w,abc:[a,b,c].map(String),x:String(x),y:String(y)})}
     }
     if(hits)positive++;largest=Math.max(largest,hits);
   }
   if((hi-first)/s>4000)divisors(factor(V),true,1,hi,tryP);else for(let p=first;p<=hi;p+=s)tryP(p);
 }
 return {upper,nLo,nHi,lower,gap,cutoff,required,rows,divisible,eligible,tests,positive,largest,controls};
}

function primitiveV(abc,marks){const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;const [a,b,c]=abc.map(BigInt),d=b-a,e=c-b,J=d*e*(c-a);let D=1n;for(const [xx,yy] of [[0,1],...marks]){const x=BigInt(xx),A=1n+a*x,B=1n+b*x,C=1n+c*x;const g=[c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].reduce(gcd);D=lcm(D,J/g*BigInt(yy))}const v=a*a*c*D*D/(d*(c-a)**2n);if(v*d*(c-a)**2n!==a*a*c*D*D)throw Error('integer scale');return v}

function leastVForPairs(models){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;let min=null,achievers=[];
 for(const {abc,marks} of models){
  const [a,b,c]=abc.map(BigInt),d=b-a,e=c-b,J=d*e*(c-a);
  const raws=[[0,1],...marks].map(([xv,yv])=>{const x=BigInt(xv),A=1n+a*x,B=1n+b*x,C=1n+c*x;const g=[c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].reduce(gcd);return J/g*BigInt(yv)});
  for(let i=1;i<raws.length;i++)for(let j=i+1;j<raws.length;j++){const D=lcm(lcm(raws[0],raws[i]),raws[j]),V=a*a*c*D*D/(d*(c-a)**2n);if(V*d*(c-a)**2n!==a*a*c*D*D)throw Error('nonintegral primitive V');if(min===null||V<min){min=V;achievers=[]}if(V===min)achievers.push({abc,marks:[marks[i-1],marks[j-1]],D:String(D)})}
 }return {value:String(min),achievers};
}
const data=read('./reciprocal-V-receipt.json'),stats={rows:0,divisible:0,eligible:0,tests:0,positive:0};
for(const expected of data.byN){
  const actual=reciprocalVolume(expected.upper,expected.nLo,expected.nHi);
  assert.deepEqual(actual,expected);
  for(const key of Object.keys(stats))stats[key]+=actual[key];
}
assert.equal(data.byN[0].nLo,1);assert(data.byN.at(-1).nHi>=3162);
for(let j=1;j<data.byN.length;j++)assert.equal(data.byN[j].nLo,data.byN[j-1].nHi+1);
assert.deepEqual(stats,{rows:7882470,divisible:6417701,eligible:6029249,tests:102268880,positive:0});
const small=ordinateRange(1,100000,2);
const models=[...new Map(small.hits.map(row=>[String(row.abc),row])).values()];
assert.deepEqual([models.length,small.work],[5042,9815852]);
assert.deepEqual(leastVForPairs(models),data.twoMinimum);
assert.deepEqual(reciprocalVolume(40572,42,42,40572,900,10),data.positiveControl);
const five=read('./three-small-ordinates-fibers.json').filter(r=>r.marks.length===5);
assert.equal(five.length,6);
const scales=five.map(r=>({abc:r.abc,V:String(primitiveV(r.abc,r.marks))}));
assert.deepEqual(scales,data.exceptionalFive);
for(const row of scales)assert(BigInt(row.V)>10000000n);
console.log(JSON.stringify({stats,twoMinimum:data.twoMinimum,control:data.positiveControl.controls,checkedFive:five.length}));
