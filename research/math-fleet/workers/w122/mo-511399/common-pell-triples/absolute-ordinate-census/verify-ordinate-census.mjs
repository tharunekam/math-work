import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

export function ordinateRange(yLo,yHi,threshold=5) {
  if(yLo<1||yHi>90000000||!Number.isInteger(yHi)||threshold<2)throw Error('Unsupported exact arithmetic window');
  const spf=new Uint32Array(yHi+1);
  for(let p=2;p<=yHi;p++)if(!spf[p]){
    spf[p]=p;
    if(p*p<=yHi)for(let m=p*p;m<=yHi;m+=p)if(!spf[m])spf[m]=p;
  }
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a};
  const hits=[];let factorizations=0,eligible=0,work=0;
  const cap=threshold;
  for(let y=yLo;y<=yHi;y++){
    let yy=y;
    const fac=[];
    while(yy>1){const p=spf[yy];let e=0;while(yy%p===0){yy/=p;e++}fac.push([p,2*e])}
    const sq=y*y;
    const divs=[1];
    for(const [p,e] of fac){const size=divs.length;for(let k=1,q=p;k<=e;k++,q*=p)for(let i=0;i<size;i++)divs.push(divs[i]*q)}
    divs.sort((a,b)=>a-b);
    for(let i=1;i<divs.length;i++){
      const A=divs[i];if(A>Math.cbrt(sq)+1)break;
      const rest=sq/A;
      for(let j=i+1;j<divs.length;j++){
        const B=divs[j];if(B*B>=rest)break;
        if(rest%B)continue;
        const C=rest/B;factorizations++;
        const x=gcd(gcd(A-1,B-1),C-1);
        if(x<cap)continue;
        eligible++;
        const a=(A-1)/x,b=(B-1)/x,c=(C-1)/x;
        const marks=[];
        for(let k=1;k<x;k++){
          if(marks.length+(x-k)<cap-1)break;
          const z=(1+a*k)*(1+b*k)*(1+c*k),u=Math.floor(Math.sqrt(z));
          work++;
          if(u*u===z)marks.push([k,u]);
        }
        if(marks.length>=cap-1)hits.push({abc:[a,b,c],marks:[...marks,[x,y]]});
      }
    }
  }
  return {yLo,yHi,threshold,factorizations,eligible,work,hits};
}

export function orderedTripleControl(lo,hi){
 const exp=new Uint32Array(hi+1);for(let p=2;p<=hi;p++){if(exp[p])continue;for(let k=p;k<=hi;k+=p)if(!exp[k])exp[k]=p}
 let out=0;for(let y=Math.max(2,lo);y<=hi;y++){let n=y,prod=1,sqTau=1,tau=1,isCube=true;while(n>1){const p=exp[n];let e=0;do{n/=p;e++}while(n%p===0);prod*=(2*e+2)*(2*e+1)/2;sqTau*=2*e+1;tau*=e+1;if(e%3)isCube=false}const ordered=prod-3*sqTau+3-3*(tau-2)+2*Number(isCube);if(ordered%6)throw Error('symmetric orbit count');out+=ordered/6}return out;
}
function smallGapCensus(threshold,limit,enumerate){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const hits=[];
 let minimum=BigInt(limit)+1n,subsets=0;
 for(const row of enumerate(1,limit,threshold).hits){
   const [a,b,c]=row.abc.map(BigInt),d=b-a,e=c-b,J=d*e*(c-a);
   const steps=[[0,1],...row.marks].map(([xx,yy])=>{const x=BigInt(xx),A=1n+a*x,B=1n+b*x,C=1n+c*x;
    return BigInt(yy)*(J/[c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].reduce(gcd))});
   const last=row.marks.length-1;
   function choose(i,need,D,I){
     if(need===0){subsets++;D=lcm(D,steps[last+1]);
       if(D>minimum)return;
       const example={abc:row.abc,marks:[...I.map(i=>row.marks[i]),row.marks[last]]};
       if(D<minimum){minimum=D;hits.length=0}hits.push(example);return}
     if(last-i<need)return;
     choose(i+1,need,D,I);choose(i+1,need-1,lcm(D,steps[i+1]),[...I,i]);
   }
   choose(0,threshold-1,steps[0],[]);
 }
 return {threshold,limit,subsets,minimum:String(minimum),hits};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const receipt=JSON.parse(readFileSync(new URL('./ordinate-census.json',import.meta.url),'utf8'));
  const chunks=receipt.chunks.map(({yLo,yHi,threshold})=>ordinateRange(yLo,yHi,threshold));
  assert.deepEqual(chunks,receipt.chunks);
  assert.equal(chunks[0].yLo,1);
  for(let i=1;i<chunks.length;i++)assert.equal(chunks[i].yLo,chunks[i-1].yHi+1);
  const total=chunks.reduce((s,r)=>s+r.factorizations,0);
  assert.equal(orderedTripleControl(1,chunks.at(-1).yHi),total);
  for(const expected of receipt.small)assert.deepEqual(ordinateRange(expected.yLo,expected.yHi,expected.threshold),expected);
  console.log(JSON.stringify({bound:chunks.at(-1).yHi,factorizations:total,hits:chunks.flatMap(r=>r.hits)}));
  
    for(const expected of receipt.gapMinima){
    assert.deepEqual(smallGapCensus(expected.threshold,expected.limit,ordinateRange),expected);
  }
  
}
