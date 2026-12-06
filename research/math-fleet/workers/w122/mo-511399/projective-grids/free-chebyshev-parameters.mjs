import {pathToFileURL} from 'node:url';
import {root} from './two-marked-family.mjs';

export function freeChebyshevSearch(Bnum,bLimit,xLimit,mode='free') {
  if(![Bnum,bLimit,xLimit].every(Number.isSafeInteger)||Bnum<3||bLimit<1||xLimit<1)throw Error('Expected positive exact integer search bounds');
  if(!['free','line-plus','line-minus'].includes(mode)||(mode!=='free'&&Bnum!==6))throw Error('Unsupported coefficient parameter sequence');
  const sign=mode==='line-minus'?-1n:1n;
  const B=BigInt(Bnum),a=B%2n?1n:B%4n===0n?4n:8n,h=(B*B-4n)/a;
  const u=B*(B-2n)/a,v=B*(B+2n)/a,A=B*h,models=new Map();
  const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x};
  const moduli=[64];
  for(let p=3;p<=127;p+=2){
    let prime=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break}
    if(prime)moduli.push(p);
  }
  const squareTables=moduli.map(p=>{
    const squares=new Uint8Array(p);
    for(let z=0;z<p;z++)squares[z*z%p]=1;
    return {p,squares};
  });
  let admissibleModels=0,noncontrolInputs=0,residueSurvivors=0,movingControls=0;
  const scaleCounts={};
  for(let g=1;g<=Number(a);g++){
    if(Number(a)%g)continue;
    const G=BigInt(g),smallA=Number(a/G),qLimit=Math.floor(bLimit/g),words=Math.ceil(qLimit/32);
    const eligible=new Uint32Array(words);
    let numberAtScale=0;
    for(let q=1;q<=qLimit;q++){
      if((mode==='free'&&g*q===Number(a))||gcd(q,smallA)!==1)continue;
      eligible[(q-1)>>>5]|=1<<((q-1)&31);numberAtScale++;
    }
    if(!numberAtScale)continue;
    scaleCounts[g]=numberAtScale;admissibleModels+=numberAtScale;
    const known=[u*G,v*G];
    const tables=squareTables.map(({p,squares})=>{
      const P=BigInt(p);
      const coefficients=[A*A*G*G,3n*B*A*G,3n*(B*B-1n)].map(z=>Number(z%P));
      const c=new Uint16Array(p),bResidues=new Uint16Array(p);
      for(let q=0;q<p;q++){
        const t=mode==='free'?q:((3*q*(16*g*q+3*Number(sign)))%p+p)%p;
        bResidues[q]=t;
        c[q]=(((coefficients[0]*t+coefficients[1])%p*t+coefficients[2])%p*t+smallA)%p;
      }
      return {p,squares,c,bResidues};
    });
    for(let x=1;x<=xLimit;x++){
      const X=BigInt(x);
      if(known.includes(X))continue;
      noncontrolInputs+=numberAtScale;
      const masks=tables.map(({p,squares,c,bResidues})=>{
        const m=x%p,first=(1+smallA*m)%p,valid=new Uint8Array(p);
        let count=0;
        for(let q=0;q<p;q++){
          const value=first*((1+bResidues[q]*m)%p)%p*((1+c[q]*m)%p)%p;
          valid[q]=squares[value];count+=valid[q];
        }
        const byOffset=new Uint32Array(p);
        let bits=0;
        for(let j=0;j<32;j++)bits|=valid[j%p]<<j;
        for(let start=0;start<p;start++){
          byOffset[start]=bits;
          bits=(bits>>>1)|(valid[(start+32)%p]<<31);
        }
        return {p,count,byOffset};
      }).sort((a,b)=>a.count*b.p-b.count*a.p);
      for(let word=0;word<words;word++){
        let bits=eligible[word];
        for(const row of masks){
          bits&=row.byOffset[(32*word+1)%row.p];
          if(!bits)break;
        }
        while(bits){
          const bit=bits&-bits,q=32*word+32-Math.clz32(bit);
          bits^=bit;
          residueSurvivors++;
          const index=BigInt(g*q),b=mode==='free'?index:3n*index*(16n*index+3n*sign),c=A*A*b**3n+3n*B*A*b*b+3n*(B*B-1n)*b+a;
          const abc=[a/G,b/G,c/G].sort((p,q)=>p<q?-1:1);
          const m=G*(c-a-b)/(a*b);
          const moving=mode==='free'?[m]:[m,G*(24n*b+10n)];
          if(moving.includes(X)){movingControls++;continue;}
          const n=abc.reduce((z,t)=>z*(1n+t*X),1n),y=root(n);
          if(y*y!==n)continue;
          const key=abc.join(',');
          if(!models.has(key)){
            const marks=[...new Set([...known,...moving].map(String))].map(BigInt);
            if(marks.length!==2+moving.length)throw Error('Unexpected coincident constructed inputs');
            for(const value of marks){
              const p=abc.reduce((s,t)=>s*(1n+t*value),1n);
              if(root(p)**2n!==p)throw Error('Constructed input identity');
            }
            models.set(key,{B:Bnum,b:String(b),...(mode==='free'?{}:{mode,index:String(index)}),scale:g,abc:abc.map(String),known:marks.map(String),extra:[]});
          }
          models.get(key).extra.push([String(X),String(y)]);
        }
      }
    }
  }
  return {B:Bnum,bLimit,xLimit,...(mode==='free'?{}:{mode}),admissibleModels,scaleCounts,noncontrolInputs,residueSurvivors,movingControls,models:[...models.values()]};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const [first=3,last=32,bLimit=10000,xLimit=512]=process.argv.slice(2,6).map(Number);
  const mode=process.argv[6]||'free';
  if(![first,last].every(Number.isSafeInteger)||first<3||last<first)throw Error('Invalid B interval');
  const results=[];
  for(let B=first;B<=last;B++)results.push(freeChebyshevSearch(B,bLimit,xLimit,mode));
  console.log(JSON.stringify({results}));
}
