import { readFileSync } from 'node:fs';

function verifyFieldPairs(limit,records) {
  const fields=[], kernel=[], factors=[], base=[], parityAt=[];
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function squarefree(n) {
    const odd=[];
    for(let p=2;p*p<=n;p++){let e=0;while(n%p===0){n/=p;e++}if(e%2)odd.push(p)}
    if(n>1)odd.push(n);return odd;
  }
  for(let d=2;d<=limit;d++){
    const primes=squarefree(d);
    if(primes.reduce((a,p)=>a*p,1)!==d)continue;
    const floor=Math.floor(Math.sqrt(d));
    let offset=0,den=1,quot=floor, p0=0n,p1=1n,q0=1n,q1=0n;
    for(;;){
      const p=BigInt(quot)*p1+p0,q=BigInt(quot)*q1+q0,norm=p*p-BigInt(d)*q*q;
      if(norm===1n||norm===-1n){
        if(norm===-1n){fields.push(d);base[d]=p;kernel[d]=d;factors[d]=primes;parityAt[d]=Number(p%2n)}
        break;
      }
      [p0,p1]=[p1,p];[q0,q1]=[q1,q];
      offset=den*quot-offset;den=(d-offset*offset)/den;quot=Math.floor((floor+offset)/den);
    }
  }
  const cache=new Map();
  function traces(x,h,m) {
    const key=[x,h,m].join(',');if(cache.has(key))return cache.get(key);
    // Multiply by (x+sqrt(x^2+1))^2 to enumerate every positive odd power.
    x=Number(base[x]%BigInt(m));const d=(x*x+1)%m;
    function multiply(a,b) {return [(a[0]*b[0]+(d*a[1]%m)*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m]}
    let v=[1,0],root=[x%m,1%m];
    for(let n=h;n;n=Math.floor(n/2),root=multiply(root,root))if(n%2)v=multiply(v,root);
    const first=v,step=multiply(v,v),seq=[];
    do {seq.push(v[0]);v=multiply(v,step);if(seq.length>8*m+4)throw Error('Unexpected orbit length')}
    while(v[0]!==first[0]||v[1]!==first[1]);
    // Ramified or composite moduli can have a shorter trace period.
    let period=seq.length;
    for(let k=1;k<=seq.length;k++){
      if(seq.length%k)continue;
      if(seq.every((value,j)=>value===seq[j%k])){period=k;break}
    }
    const out=seq.slice(0,period);cache.set(key,out);return out;
  }
  function allowedDivisor(x,y) {
    let result=1;
    for(const p of factors[y]){
      if(p===2||kernel[x]%p===0)continue;
      const seq=traces(x,1,p);let h=2*seq.length,found=false;
      for(const [i,w] of seq.entries())if((1+w*w)%p===0){h=gcd(h,2*i+1);found=true}
      if(!found)return 0;
      result=result/gcd(result,h)*h;
    }
    return result;
  }
  function rejectsAtRamified(x,y,p) {
    if(!factors[y].includes(p)||kernel[x]%p===0||p===2)return false;
    return traces(x,1,p).every(v=>(1+v*v)%p!==0);
  }
  const byPair=new Map(records.map(r=>[r[0]+','+r[1],r]));
  let sameClass=0,parity=0,ramified=0,sieved=0,testModuli=0;
  for(let i=0;i<fields.length;i++)for(let j=i+1;j<fields.length;j++){
    const x=fields[i],y=fields[j];
    if(kernel[x]===kernel[y]){sameClass++;continue}
    if(parityAt[x]!==parityAt[y]){parity++;continue}
    const row=byPair.get(x+','+y);if(!row)throw Error('Missing pair '+[x,y]);
    if(row.length===3){
      if(!(rejectsAtRamified(x,y,row[2])||rejectsAtRamified(y,x,row[2])))throw Error('Invalid ramified test');
      ramified++;continue;
    }
    const [a,b,h,k,end,mods]=row;
    if(!Number.isSafeInteger(h)||!Number.isSafeInteger(k)||h<1||k<1||!(h%2)||!(k%2))throw Error('Invalid index divisor');
    if((h>1&&allowedDivisor(x,y)%h!==0)||(k>1&&allowedDivisor(y,x)%k!==0))throw Error('Unproved index divisor');
    const g=gcd(kernel[x],kernel[y]),D=(kernel[x]/g)*(kernel[y]/g);
    let untested=mods.map(m=>{
      if(!Number.isInteger(m)||m<2||m>10000)throw Error('Invalid modulus');
      const left=traces(x,h,m),right=traces(y,k,m),good=new Uint8Array(m);
      for(let n=0;n<m;n++)good[D%m*(n*n%m)%m]=1;
      return {m,left,right,good};
    });
    let previous=1,live=[0],last=0;
    for(const size of [4,8,24,120,840,2520,5040,55440,720720,...(end>720720?[end]:[])]){
      if(size>end)break;if(size%previous)throw Error('Index divisibility');
      const ready=untested.filter(t=>size%t.left.length===0&&size%t.right.length===0);
      untested=untested.filter(t=>!ready.includes(t));
      const next=[];
      for(const pair of live){
        for(let i=Math.floor(pair/previous);i<size;i+=previous){
          for(let j=pair%previous;j<size;j+=previous){
            if(ready.every(t=>t.good[(1+t.left[i%t.left.length]*t.right[j%t.right.length])%t.m]))next.push(i*size+j)
          }
        }
      }
      previous=size;last=size;live=next;
      if(!live.length)break;
    }
    if(live.length||last>end)throw Error('An index pair survived '+[a,b]);
    sieved++;testModuli+=mods.length;
  }
  if(byPair.size!==records.length||byPair.size!==ramified+sieved)throw Error('Duplicate or extraneous row');
  return {limit,fields:fields.length,pairs:parity+ramified+sieved,sameClass,parity,ramified,sieved,testModuli};
}


const records=JSON.parse(readFileSync(new URL('./bounded-kernel-certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyFieldPairs(2000,records)));
