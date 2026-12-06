import {pathToFileURL} from 'node:url';
import {integerSquareRoot} from './verify.mjs';

function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function squarefreeTable(maximum) {
  const factor=new Uint32Array(maximum+1);
  const kernel=new Uint32Array(maximum+1);kernel[1]=1;
  for(let p=2;p<=maximum;p++) if(!factor[p])
    for(let n=p;n<=maximum;n+=p) if(!factor[n]) factor[n]=p;
  for(let n=2;n<=maximum;n++) {
    const p=factor[n],d=kernel[n/p];
    kernel[n]=d%p===0?d/p:d*p;
  }
  return kernel;
}
function mix(value) {
  value^=value>>>16;value=Math.imul(value,0x85ebca6b);value^=value>>>13;
  return value>>>0;
}
export function census(first,last,limit,height) {
  if(![first,last,limit,height].every(Number.isSafeInteger)||first<1||last<first||
      last>=limit-1||height<1||1+height*limit>=4294967296||
      (1+height*limit)**2>Number.MAX_SAFE_INTEGER) throw Error('Invalid exact input box');
  const kernels=squarefreeTable(1+height*limit),radix=height+1;
  let size=1;while(size<2*limit)size*=2;
  const mask=size-1,indices=[];
  for(let x=1;x<=height;x++) {
    const values=new Uint32Array(limit+1),keys=new Uint32Array(size);
    const heads=new Uint32Array(size),next=new Uint32Array(limit+1);
    for(let c=1;c<=limit;c++) {
      const d=kernels[1+x*c];values[c]=d;
      let slot=mix(d)&mask;
      while(heads[slot]&&keys[slot]!==d)slot=(slot+1)&mask;
      keys[slot]=d;next[c]=heads[slot];heads[slot]=c;
    }
    indices.push({x,values,keys,heads,next});
  }
  const strong=[],counts=[];
  for(let a=first;a<=last;a++) {
    const hits=new Map,three=new Map;
    let incidences=0;
    for(const {x,values,keys,heads,next} of indices) {
      const ak=values[a],bound=1+x*limit;
      for(let b=a+1;b<limit;b++) {
        const bk=values[b],g=gcd(ak,bk),want=(ak/g)*(bk/g);
        if(want>bound)continue;
        let slot=mix(want)&mask;
        while(heads[slot]&&keys[slot]!==want)slot=(slot+1)&mask;
        for(let c=heads[slot];c>b;c=next[c]) {
          incidences++;
          const key=b*(limit+1)+c,old=hits.get(key);
          if(old===undefined)hits.set(key,x);
          else if(old>0)hits.set(key,-(old*radix+x));
          else if(old<0) {
            const code=-old;
            three.set(key,[Math.floor(code/radix),code%radix,x]);
            hits.set(key,0);
          } else three.get(key).push(x);
        }
      }
    }
    let twoOrMore=0;for(const value of hits.values())if(value<=0)twoOrMore++;
    counts.push({a,incidences,twoOrMore,threeOrMore:three.size});
    for(const [key,marks] of three) {
      const abc=[a,Math.floor(key/(limit+1)),key%(limit+1)];
      for(const x of marks) {
        const n=abc.reduce((p,k)=>p*(1n+BigInt(k*x)),1n);
        if(integerSquareRoot(n)**2n!==n)throw Error('Invalid exact incidence');
      }
      strong.push({abc,marks});
    }
  }
  return {first,last,limit,height,counts,strong};
}

export function markedInputs(coefficients,limit) {
  const abc=coefficients.map(BigInt),moduli=[64];
  for(let p=3;p<=127;p+=2) {
    let prime=true;for(let j=3;j*j<=p;j+=2)if(p%j===0){prime=false;break;}
    if(prime)moduli.push(p);
  }
  const rows=moduli.map(p=>{
    const [a,b,c]=abc.map(z=>Number(z%BigInt(p))),squares=new Uint8Array(p),allowed=new Uint8Array(p);
    for(let i=0;i<p;i++)squares[i*i%p]=1;
    let count=0;
    for(let x=0;x<p;x++){allowed[x]=squares[((1+a*x)%p)*((1+b*x)%p)%p*((1+c*x)%p)%p];count+=allowed[x];}
    const words=new Uint32Array(p);let bits=0;
    for(let j=0;j<32;j++)bits|=allowed[j%p]<<j;
    for(let i=0;i<p;i++){words[i]=bits;bits=(bits>>>1)|(allowed[(i+32)%p]<<31);}
    return {p,count,words};
  }).sort((x,y)=>x.count*y.p-y.count*x.p);
  const marks=[];
  for(let first=1;first<=limit;first+=32) {
    let bits=-1;for(const row of rows){bits&=row.words[first%row.p];if(!bits)break;}
    while(bits) {
      const bit=bits&-bits,x=first+31-Math.clz32(bit);bits^=bit;if(x>limit)continue;
      const n=abc.reduce((p,k)=>p*(1n+BigInt(x)*k),1n),y=integerSquareRoot(n);
      if(y*y===n)marks.push(String(x));
    }
  }
  return marks;
}
export function projectStrong(rows,limit) {
  const all=new Map;
  for(const row of rows) {
    const g=gcd(gcd(row.abc[0],row.abc[1]),row.abc[2]),key=row.abc.map(a=>a/g).join(',');
    if(!all.has(key))all.set(key,new Set);
    for(const x of row.marks)all.get(key).add(String(x*g));
  }
  const models=[];
  for(const [key,inherited] of all) {
    const abc=key.split(',').map(BigInt),[a,b,c]=abc;
    const marks=new Set(markedInputs(abc,limit));
    for(const x of inherited) {
      if(BigInt(x)<=BigInt(limit)&&!marks.has(x))throw Error('Missing inherited mark');
      marks.add(x);
    }
    const regular=c-a-b;
    if(regular>0n&&regular%(a*b)===0n)marks.add(String(regular/(a*b)));
    const ordered=[...marks].map(BigInt).sort((a,b)=>a<b?-1:1).map(x=>{
      const product=abc.reduce((p,k)=>p*(1n+k*x),1n),y=integerSquareRoot(product);
      if(y*y!==product)throw Error('Invalid normalized positive input');
      return [String(x),String(y)];
    });
    models.push({abc:abc.map(String),marks:ordered});
  }
  return models;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [first=1,last=64,limit=32768,height=256,inputLimit=262144]=process.argv.slice(2).map(Number);
  const result=census(first,last,limit,height),models=projectStrong(result.strong,inputLimit);
  console.log(JSON.stringify({bounds:[first,last,limit,height,inputLimit],counts:result.counts,strong:result.strong,models}));
}
