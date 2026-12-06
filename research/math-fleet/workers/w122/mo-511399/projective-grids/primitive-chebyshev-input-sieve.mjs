import {pathToFileURL} from 'node:url';
import {root, unit} from './complete-three-fibers.mjs';

export function primitivePellSieve(Bnumber, powerLimit=2000, inputLimit=8192) {
  if (![Bnumber,powerLimit,inputLimit].every(Number.isSafeInteger) ||
      Bnumber<3 || powerLimit<0 || inputLimit<0 ||
      BigInt(Bnumber)*(BigInt(Bnumber)+2n)>BigInt(Number.MAX_SAFE_INTEGER)) {
    throw Error('Expected exact integer parameters and representable fixed inputs');
  }
  const B=BigInt(Bnumber),a=B%2n?1n:B%4n===0n?4n:8n;
  const D=B*B-3n,h=(B*B-4n)/a,u=B*(B-2n)/a,v=B*(B+2n)/a,A=B*h;
  const [P,Q]=unit(D);
  if(P*P-D*Q*Q!==1n)throw Error('Unit norm');
  const numerators=[A*A,3n*B*A,3n*B*B-4n];
  if(numerators.some(n=>n%a))throw Error('Moving input integrality');
  const movingCoefficients=numerators.map(n=>n/a);
  const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x};
  const modulusList=[64];
  for(let p=3;p<=257;p+=2){
    let prime=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break}
    if(prime)modulusList.push(p);
  }
  const squares=new Map(modulusList.map(p=>{
    const table=new Uint8Array(p);
    for(let x=0;x<p;x++)table[x*x%p]=1;
    return[p,table];
  }));
  const cache=new Map;
  function table(p,q,g){
    const key=p+','+q+','+g;
    if(cache.has(key))return cache.get(key);
    const pBig=BigInt(p),gBig=BigInt(g),aSmall=Number(a/gBig);
    const coefficients=[A*A*gBig*gBig,3n*B*A*gBig,3n*(B*B-1n)].map(x=>Number(x%pBig));
    const c=(((coefficients[0]*q+coefficients[1])%p*q+coefficients[2])%p*q+aSmall)%p;
    const allowed=new Uint8Array(p);let count=0;
    for(let x=0;x<p;x++){
      const value=((1+aSmall*x)%p)*((1+q*x)%p)%p*((1+c*x)%p)%p;
      allowed[x]=squares.get(p)[value];count+=allowed[x];
    }
    const bMod=BigInt(g*q)%pBig;
    const moving=(gBig*(movingCoefficients[0]*bMod*bMod+movingCoefficients[1]*bMod+movingCoefficients[2]))%pBig;
    for(const mark of [u*gBig,h*gBig,v*gBig,moving])if(!allowed[Number(mark%pBig)])throw Error('Known mark control');
    const value={p,allowed,ratio:count/p};
    cache.set(key,value);return value;
  }
  function multiply(left,right,modulus){
    const result=[left[0]*right[0]+D*left[1]*right[1],left[0]*right[1]+left[1]*right[0]];
    return modulus?result.map(x=>(x%modulus+modulus)%modulus):result;
  }
  function power(exponent,modulus){
    let base=[P,Q],value=[1n,0n];
    if(modulus)base=base.map(x=>x%modulus);
    while(exponent){
      if(exponent%2)value=multiply(value,base,modulus);
      base=multiply(base,base,modulus);
      exponent=Math.floor(exponent/2);
    }
    return value;
  }
  const signs=P*B-D*Q===B&&Q*B-P===1n?[1n]:[1n,-1n];
  let specializations=0,residueTests=0,movingHits=0;
  const scales={},survivors=[],extra=[];
  for(const sign of signs){
    const globalModulus=A*a,globalUnit=[P%globalModulus,Q%globalModulus];
    let globalState=[B%globalModulus,(sign+globalModulus)%globalModulus],previousIndex=0;
    const states=modulusList.map(p=>({p,modulus:A*a*BigInt(p),value:[B,sign],powers:new Map()}));
    for(let index=1;index<=powerLimit;index++){
      globalState=multiply(globalState,globalUnit,globalModulus);
      if((globalState[0]-B)%A)continue;
      if(index===1&&P*B+D*Q*sign===B)continue;
      const bResidue=(globalState[0]-B)/A;
      const scale=gcd(a,bResidue),g=Number(scale),difference=index-previousIndex;
      const rows=[];
      for(const state of states){
        if(!state.powers.has(difference))state.powers.set(difference,power(difference,state.modulus));
        state.value=multiply(state.value,state.powers.get(difference),state.modulus);
        const b=(state.value[0]-B)/A;
        if(b%scale)throw Error('Primitive residue alignment');
        rows.push(table(state.p,Number((b/scale)%BigInt(state.p)),g));
      }
      previousIndex=index;
      rows.sort((x,y)=>x.ratio-y.ratio);
      specializations++;scales[g]=(scales[g]||0)+1;
      const known=[u,h,v].map(x=>Number(x*scale));
      let exact=null;
      for(let x=1;x<=inputLimit;x++){
        if(known.includes(x))continue;
        let valid=true;
        for(const row of rows){
          residueTests++;
          if(!row.allowed[x%row.p]){valid=false;break}
        }
        if(!valid)continue;
        if(!exact){
          const [t,z]=multiply([B,sign],power(index,null),null);
          if(t*t-D*z*z!==3n||(t-B)%A)throw Error('Exact parameter reconstruction');
          const b=(t-B)/A,c=A*A*b**3n+3n*B*A*b*b+3n*(B*B-1n)*b+a;
          if(gcd(a,b)!==scale)throw Error('Primitive exact scale');
          exact={abc:[a,b,c].map(value=>value/scale),moving:scale*(movingCoefficients[0]*b*b+movingCoefficients[1]*b+movingCoefficients[2])};
        }
        if(BigInt(x)===exact.moving){movingHits++;continue;}
        survivors.push([String(sign),index,x]);
        const value=exact.abc.reduce((product,c)=>product*(1n+c*BigInt(x)),1n),y=root(value);
        if(y*y===value)extra.push({B:Bnumber,seedSign:String(sign),power:index,x,abc:exact.abc.map(String),y:String(y),moving:String(exact.moving)});
      }
    }
  }
  return {B:Bnumber,powerLimit,inputLimit,seedSigns:signs.map(String),specializations,scales,residueTests,
    markControls:4*cache.size,movingHits,survivors,extra};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [first=3,last=64,powerLimit=2000,inputLimit=8192] = process.argv.slice(2).map(Number);
  if (!Number.isSafeInteger(first) || !Number.isSafeInteger(last) || first<3 || last<first) {
    throw Error('Expected an increasing integer B range starting at 3 or greater');
  }
  const results = [];
  for (let B=first; B<=last; B++) results.push(primitivePellSieve(B,powerLimit,inputLimit));
  console.log(JSON.stringify({results}));
}
