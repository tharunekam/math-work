import {pathToFileURL} from 'node:url';
import {integerSquareRoot} from './verify.mjs';
import {projectStrong} from './coefficient-incidences.mjs';

export function wideIncidences(first,last,C,H) {
  if(![first,last,C,H].every(Number.isSafeInteger)||first<1||last<first||last>=C-1||
    H<1||1+C*H>=4294967296||(1+C*H)**2>=Number.MAX_SAFE_INTEGER||(last+1)*(C+1)**2>=Number.MAX_SAFE_INTEGER)
    throw Error('Wide box exceeds exact bounds');
  const cap=Math.floor(Math.sqrt(1+C*H)),composite=new Uint8Array(cap+1),primes=[];
  for(let p=2;p<=cap;p++)if(!composite[p]){primes.push(p);for(let j=p*p;j<=cap;j+=p)composite[j]=1;}
  let size=1;while(size<2*C)size*=2;
  const mask=size-1,keys=new Uint32Array(size),heads=new Uint32Array(size),next=new Uint32Array(C+1);
  const remaining=new Uint32Array(C+1),kernel=new Uint32Array(C+1);
  const bloomBits=2**28,bloomMask=bloomBits-1,bloom=new Uint32Array(bloomBits/32);
  const twice=new Set,promoted=new Set,counts=[];
  function hash(x){x^=x>>>16;x=Math.imul(x,0x85ebca6b);x^=x>>>13;x=Math.imul(x,0xc2b2ae35);return (x^(x>>>16))>>>0;}
  function slot(key){
    let pos=hash(key)&mask;while(heads[pos]&&keys[pos]!==key)pos=(pos+1)&mask;return pos;
  }
  for(let x=1;x<=H;x++){
    const bound=1+x*C;heads.fill(0);kernel.fill(1);
    for(let i=first;i<=C;i++)remaining[i]=1+x*i;
    for(const p of primes){
      if(p*p>bound)break;if(x%p===0)continue;
      let n=x%p,m=p,r=1,t=0;
      while(m){const q=Math.floor(n/m);[n,m]=[m,n-q*m];[r,t]=[t,r-q*t];}
      let start=(((-r)%p)+p)%p;if(start<first)start+=p*Math.ceil((first-start)/p);
      for(let i=start;i<=C;i+=p){let v=remaining[i],odd=false;while(v%p===0){v/=p;odd=!odd;}
        remaining[i]=v;if(odd)kernel[i]*=p;}
    }
    for(let i=first;i<=C;i++){
      const d=kernel[i]*remaining[i];kernel[i]=d;const pos=slot(d);keys[pos]=d;next[i]=heads[pos];heads[pos]=i;
    }
    let incidences=0;
    for(let a=first;a<=last;a++){
      const ak=kernel[a],divisor=new Uint32Array(ak);divisor.fill(1);
      let rest=ak;
      for(let p=2;p*p<=rest;p++)if(rest%p===0){for(let d=0;d<ak;d+=p)divisor[d]*=p;rest/=p;}
      if(rest>1)for(let d=0;d<ak;d+=rest)divisor[d]*=rest;
      for(let b=a+1;b<C;b++){
        const bk=kernel[b],g=divisor[bk%ak],want=ak*bk/(g*g);if(want>bound)continue;
        for(let c=heads[slot(want)];c>b;c=next[c]){
          incidences++;const key=(a*(C+1)+b)*(C+1)+c;
          const lo=key>>>0,hi=Math.floor(key/4294967296),h1=hash(lo^Math.imul(hi,0x9e3779b9));
          const h2=hash((lo^0x7f4a7c15)^Math.imul(hi,0x27d4eb2d))|1;
          let prior=true;
          for(let j=0;j<3;j++){
            const bit=(h1+j*h2)&bloomMask,word=bit>>>5,flag=1<<(bit&31);
            if((bloom[word]&flag)===0)prior=false;
            bloom[word]|=flag;
          }
          if(prior){if(twice.has(key))promoted.add(key);else twice.add(key);}
        }
      }
    }
    counts.push(incidences);
  }
  const strong=[];
  for(const key of promoted){
    const x0=Math.floor(key/(C+1)),abc=[Math.floor(x0/(C+1)),x0%(C+1),key%(C+1)];
    const marks=[];for(let x=1;x<=H;x++){
      const z=abc.reduce((p,a)=>p*(1n+BigInt(x*a)),1n);
      if(integerSquareRoot(z)**2n===z)marks.push(x);
    }
    if(marks.length>=3)strong.push({abc,marks});
  }
  strong.sort((a,b)=>a.abc[0]-b.abc[0]||a.abc[1]-b.abc[1]||a.abc[2]-b.abc[2]);
  return {first,last,C,H,counts,twiceFilter:twice.size,promoted:promoted.size,strong};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [first=1,last=8,C=65536,H=1024,inputLimit=262144]=process.argv.slice(2).map(Number);
  const result=wideIncidences(first,last,C,H);
  console.log(JSON.stringify({...result,inputLimit,models:projectStrong(result.strong,inputLimit)}));
}
