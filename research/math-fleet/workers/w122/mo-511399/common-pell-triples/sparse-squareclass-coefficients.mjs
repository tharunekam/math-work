import {pathToFileURL} from 'node:url';
import {integerSquareRoot} from './verify.mjs';
import {projectStrong} from './coefficient-incidences.mjs';

export function sparseCoefficientPairs(a,limit,classLimit,squarePartLimit) {
  if(![a,limit,classLimit,squarePartLimit].every(Number.isSafeInteger)||a<1||a>=limit-1||
    classLimit<1||squarePartLimit<1)throw Error('Invalid sparse coefficient bounds');
  const inputs=[];
  for(let d=1;d<=classLimit;d++){
    let squarefree=true;for(let p=2;p*p<=d;p++)if(d%(p*p)===0){squarefree=false;break;}
    if(!squarefree)continue;
    for(let s=1;s<=squarePartLimit;s++){const n=d*s*s-1;if(n>0&&n%a===0)inputs.push({x:n/a,d,s});}
  }
  inputs.sort((p,q)=>p.x-q.x);
  if(new Set(inputs.map(t=>t.x)).size!==inputs.length)throw Error('Repeated parameterized input');
  const maxVal=1+Math.max(...inputs.map(t=>t.x))*limit;
  if(!Number.isSafeInteger(maxVal)||maxVal*classLimit>=Number.MAX_SAFE_INTEGER||limit*limit>=Number.MAX_SAFE_INTEGER)
    throw Error('Imprecise arithmetic progression');
  const cap=Math.floor(Math.sqrt(maxVal)),composite=new Uint8Array(cap+1),primes=[];
  for(let p=2;p<=cap;p++)if(!composite[p]){
    primes.push(p);for(let z=p*p;z<=cap;z+=p)composite[z]=1;
  }
  let size=1;while(size<2*limit)size*=2;
  const mask=size-1,remaining=new Float64Array(limit+1),kernel=new Float64Array(limit+1);
  const keys=new Float64Array(size),heads=new Uint32Array(size),next=new Uint32Array(limit+1);
  function slot(key) {
    const hash=(Math.imul(key>>>0,0x85ebca6b)^Math.imul(Math.floor(key/4294967296),0xc2b2ae35))>>>0;
    let p=(hash^(hash>>>16))&mask;
    while(heads[p]&&keys[p]!==key)p=(p+1)&mask;
    return p;
  }
  const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;};
  const hits=new Map,three=new Map,radix=inputs.length+1,counts=[];
  for(let index=0;index<inputs.length;index++){
    const {x,d}=inputs[index],bound=1+x*limit,token=index+1;
    heads.fill(0);kernel.fill(1);
    for(let b=a+1;b<=limit;b++)remaining[b]=1+x*b;
    for(const p of primes) {
      if(p*p>bound)break;if(x%p===0)continue;
      let f=x%p,h=p,r=1,t=0;
      while(h){const q=Math.floor(f/h);[f,h]=[h,f-q*h];[r,t]=[t,r-q*t];}
      let start=(((-r)%p)+p)%p;if(start<=a)start+=p*Math.ceil((a+1-start)/p);
      for(let b=start;b<=limit;b+=p){
        let n=remaining[b],odd=false;
        while(n%p===0){n/=p;odd=!odd;}
        remaining[b]=n;if(odd)kernel[b]*=p;
      }
    }
    for(let b=a+1;b<=limit;b++){
      const key=kernel[b]*remaining[b];kernel[b]=key;
      const i=slot(key);keys[i]=key;next[b]=heads[i];heads[i]=b;
    }
    let count=0;
    for(let b=a+1;b<limit;b++){
      const h=gcd(d,kernel[b]),want=(d/h)*(kernel[b]/h);if(want>bound)continue;
      for(let c=heads[slot(want)];c>b;c=next[c]){
        count++;
        const key=b*(limit+1)+c,old=hits.get(key);
        if(old===undefined)hits.set(key,token);
        else if(old>0)hits.set(key,-(old*radix+token));
        else if(old<0){
          const code=-old;
          three.set(key,[inputs[Math.floor(code/radix)-1].x,inputs[code%radix-1].x,x]);hits.set(key,0);
        }else three.get(key).push(x);
      }
    }
    counts.push(count);
  }
  const strong=[];
  for(const [key,marks] of three) {
    const abc=[a,Math.floor(key/(limit+1)),key%(limit+1)];
    for(const x of marks){
      const n=abc.reduce((t,z)=>t*(1n+BigInt(x)*BigInt(z)),1n);
      if(integerSquareRoot(n)**2n!==n)throw Error('Sparse incidence failed');
    }
    strong.push({abc,marks});
  }
  return {a,limit,classLimit,squarePartLimit,inputs,counts,strong};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [a=1,limit=100000,classLimit=16,squarePartLimit=64,inputLimit=262144]=process.argv.slice(2).map(Number);
  const result=sparseCoefficientPairs(a,limit,classLimit,squarePartLimit);
  console.log(JSON.stringify({...result,inputLimit,models:projectStrong(result.strong,inputLimit)}));
}
