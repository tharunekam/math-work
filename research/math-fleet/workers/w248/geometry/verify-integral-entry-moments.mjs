import assert from "node:assert/strict";
import {halfBall} from "./primitive-line-kernel.mjs";
function momentRows(p,N){
 const make=()=>Array(p+1).fill(0n),coef=Array.from({length:p+1},(_,j)=>{
  const x=[1n];for(let i=1;i<=j;i++)x.push(x[i-1]*BigInt(j-i+1)/BigInt(i));return x;
 });
 const v=make();v[0]=v[p]=1n;
 const seq=[v],E=[];
 for(let d=0;d<=N;d++){
  if(d){const x=make(),u=seq[d-1],w=d>=2?seq[d-2]:make();for(let j=0;j<=p;j++)for(let k=0;k<=j;k++)
   x[j]+=coef[j][k]*(u[k]+w[p-j+k]);seq.push(x);}
  const a=seq[d],b=d?seq[d-1]:make();E.push(2n*(a[0]+a[p]+b[0]+b[p])-(d<=1?2n:0n));
 }
 return E;
}
function actualBfs(pmax,N){
 const sums=Array.from({length:pmax},()=>Array(N+1).fill(0n)),I=[1,0,0,1],seen=new Set([I.join()]),queue=[I];
 let first=0;
 for(let d=0;d<=N;d++){const stop=queue.length;
  while(first<stop){const a=queue[first++];for(const x of a){const k=BigInt(Math.abs(x));let h=1n;for(let p=0;p<pmax;p++){h*=k;sums[p][d]+=h;}}
   if(d===N)continue;const [A,B,C,D]=a;for(let y of [[B,-A,D,-C],[A,A+B,C,C+D],[A,B-A,C,D-C]]){
    if(y.find(z=>z!==0)<0)y=y.map(z=>-z);const k=y.join();if(!seen.has(k)){seen.add(k);queue.push(y);}
   }
  }
 }
 return {sums,matrices:queue.length};
}
function rationalSeries(num,den,N){const r=[];for(let i=0;i<=N;i++){let a=BigInt(num[i]??0);for(let j=1;j<den.length&&j<=i;j++)a-=BigInt(den[j])*r[i-j];r.push(a);}return r;}
function at(num,den,poly){let r=0n;for(let k=0;k<poly.length;k++)r+=BigInt(poly[k])*num**BigInt(k)*den**BigInt(poly.length-1-k);return r;}

const D=[1,-3,1,0,-3,1,1],N=[2,2,2,2,0,-2,-4,-2];
assert.deepEqual(momentRows(1,70),rationalSeries([2,4,4,2,2,2],[1,-2,0,0,-1],70));
assert.deepEqual(momentRows(2,70),rationalSeries(N,D,70));
const actual=actualBfs(5,17);assert.equal(actual.matrices,21886);
for(let p=1;p<=5;p++)assert.deepEqual(actual.sums[p-1],momentRows(p,17));
const second=Array(24).fill(0n);
halfBall(23,(a,b,c,d,j)=>{second[j]+=BigInt(a*a+b*b+c*c+d*d)});
assert.deepEqual(second,momentRows(2,23));assert.equal(second[23],41755402742n);
assert(at(100000000n,275685542n,D)<0n);assert(at(100000000n,275685543n,D)>0n);
console.log(JSON.stringify({independent_integral_states:actual.matrices,powers:[1,2,3,4,5],second_at_23:second[23].toString(),series_through:70,rho2:["2.75685542","2.75685543"]}));
