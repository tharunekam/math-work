import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {integerSquareRoot} from './verify.mjs';

export function completeBoundedClasses(abcText,inputLimit){
  const abc=abcText.map(BigInt),[a,b,c]=abc,limit=BigInt(inputLimit);
  if(!(0n<a&&a<b&&b<c)||a>512n||c>10000000000000n||limit<1n)throw Error('Unsupported finite squareclass box');
  function differencePrimes(n){
    let v=Number(n);const out=[];
    for(let p=2;p*p<=v;p+=(p===2?1:2))if(v%p===0){out.push(p);while(v%p===0)v/=p;}
    if(v>1)out.push(v);return out;
  }
  const primes=[...new Set([...differencePrimes(b-a),...differencePrimes(c-a)])].filter(p=>a%BigInt(p));
  let ds=[1n];for(const p of primes)ds=ds.concat(ds.map(d=>d*BigInt(p)));
  const moduli=[64];for(let p=3;p<=127;p+=2){let prime=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break;}if(prime)moduli.push(p);}
  const tables=moduli.map(p=>{
    const P=BigInt(p),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
    return {p,P,sq,A:Number(a%P),B:Number(b%P),C:Number(c%P)};
  });
  const marks=new Map();
  let squareParts=0,modularSurvivors=0,nonemptyClasses=0;
  for(const d of ds){
    const bound=integerSquareRoot((a*limit+1n)/d);if(bound<1n)continue;
    const end=Number(bound);if(!Number.isSafeInteger(end))throw Error('Square-part bound');
    nonemptyClasses++;squareParts+=end;
    const rows=tables.map(({p,P,A,B,C,sq})=>{
      const D=Number(d%P),allowed=new Uint8Array(p);let count=0;
      for(let s=0;s<p;s++){
        const v=(D*(s*s%p)+p-1)%p;
        allowed[s]=sq[(D*((A+B*v)%p)%p)*((A+C*v)%p)%p];count+=allowed[s];
      }
      return {p,count,allowed};
    }).sort((r,s)=>r.count*s.p-s.count*r.p);
    if(rows[0].count===0)continue;
    if(a>1n){
      const p=Number(a),D=Number(d%a),allowed=new Uint8Array(p);let count=0;
      for(let s=0;s<p;s++){allowed[s]=(D*s*s%p===1)?1:0;count+=allowed[s];}
      if(!count)continue;
      rows.unshift({p,count,allowed});
    }
    for(const row of rows){
      const {p,allowed}=row,words=new Uint32Array(p);let bits=0;
      for(let j=0;j<32;j++)bits|=allowed[j%p]<<j;
      for(let s=0;s<p;s++){words[s]=bits;bits=(bits>>>1)|(allowed[(s+32)%p]<<31);}
      row.words=words;
    }
    for(let first=1;first<=end;first+=32){
      let bits=-1;for(const row of rows){bits&=row.words[first%row.p];if(!bits)break;}
      while(bits){
        const bit=bits&-bits,s=first+31-Math.clz32(bit);bits^=bit;if(s>end)continue;
        modularSurvivors++;
        const n=d*BigInt(s)**2n-1n;if(n<=0n||n%a)continue;
        const x=n/a;if(x>limit)throw Error('Square-part stopping invariant');
        const product=(1n+a*x)*(1n+b*x)*(1n+c*x),y=integerSquareRoot(product);
        if(y*y===product)marks.set(String(x),String(y));
      }
    }
  }
  const sorted=[...marks].sort((r,s)=>BigInt(r[0])<BigInt(s[0])?-1:1);
  return {abc:abc.map(String),classes:ds.length,nonemptyClasses,squareParts,modularSurvivors,marks:sorted};
}


function mixedProjectionModels(receipt){
  const models=new Map,gcd=(a,b)=>b?gcd(b,a%b):a;
  for(const q of receipt.rows) {
    for(const [a,b,c] of q.triples){
      const g=gcd(gcd(a,b),c),key=[a/g,b/g,c/g].join(',');
      if(!models.has(key))models.set(key,new Set);
      models.get(key).add(String(q.u*g));models.get(key).add(String(q.v*g));
    }
    for(const [abc,x] of q.extras)models.get(abc.join(',')).add(String(x));
  }
  return [...models].map(([key,marks])=>({abc:key.split(','),marks:[...marks].map(x=>[x])}));
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [first=0,count=100000,maxInput=1000000000000]=process.argv.slice(2).map(Number);
  const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
  const known=new Set([...read('../projective-grids/models.json'),...read('../projective-grids/fourmarks-projective-three-src.json')].map(r=>r.abc.join(',')));
  for(const m of read('../sadowski-special-fibers/census-positive-inputs.json').models)known.add(m.coefficients.join(','));
  for(const f of ['further-four-complete.json','five-incidence-complete.json','five-wide-complete.json'])
    for(const m of read(f).curves)known.add(m.abc.join(','));
  const mode=process.argv[5]??'strong';
  if(!['strong','mixed'].includes(mode))throw Error('Expected strong or mixed');
  const sources=mode==='mixed'?mixedProjectionModels(read('million-mixed-results.json')):[...read('dense-256-inputs.json').models,...read('sparse-703-inputs.json').models,
    ...read('wide-1024-results.json').models,...read('sparse-additional-seven.json').flatMap(r=>r.models)];
  const all=new Map();
  for(const row of sources){const key=row.abc.join(',');if(!known.has(key))all.set(key,row);}
  const rows=[];
  for(const m of [...all.values()].slice(first,first+count)){
    const r=completeBoundedClasses(m.abc,maxInput),seen=new Set(r.marks.map(t=>t[0]));
    for(const [x] of m.marks)if(BigInt(x)<=BigInt(maxInput)&&!seen.has(x))throw Error('Known mark missing');
    rows.push(r);
  }
  console.log(JSON.stringify({first,count:rows.length,totalPool:all.size,maxInput,rows}));
}
