import {readFileSync} from 'node:fs';
import {makeCurve,heights,constants,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';

function insist(condition,message) {
  if(!condition) throw Error(message);
}
function abs(n) { return n<0n?-n:n; }
function gcd(a,b) {
  a=abs(a);
  b=abs(b);
  while(b) {
    const remainder=a%b;
    a=b;
    b=remainder;
  }
  return a;
}
function squareRoot(n) {
  insist(n>=0n,'negative square root');
  if(n<2n) return n;
  let root=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {
    const next=(root+n/root)/2n;
    if(next>=root) return root;
    root=next;
  }
}
function mod(n,p) { return (n%p+p)%p; }
function power(base,exponent,modulus) {
  let value=1n;
  base=mod(base,modulus);
  while(exponent) {
    if(exponent%2n) value=value*base%modulus;
    base=base*base%modulus;
    exponent/=2n;
  }
  return value;
}
function parity(value) {
  let result=0;
  while(value) {
    result^=value&1;
    value>>>=1;
  }
  return result;
}
function binarySpan(values) {
  const result=new Set([0]);
  for(const value of values) {
    const old=[...result];
    for(const item of old) result.add(item^value);
  }
  return result;
}
function binaryRank(rows,width) {
  rows=rows.slice();
  let rank=0;
  for(let column=0;column<width;column++) {
    const pivot=rows.findIndex((row,index)=>index>=rank && (row&(1<<column)));
    if(pivot<0) continue;
    [rows[rank],rows[pivot]]=[rows[pivot],rows[rank]];
    for(let index=rank+1;index<rows.length;index++) if(rows[index]&(1<<column)) rows[index]^=rows[rank];
    rank++;
  }
  return rank;
}
function coordinates(n,d,roots) {
  const values=roots.map(root=>n-root*d*d);
  const zero=values.indexOf(0n);
  if(zero>=0) values[zero]=values.filter(value=>value!==0n).reduce((a,b)=>a*b,1n);
  return values;
}
function localClass(value,prime) {
  insist(value!==0n,'zero local class');
  let valuation=0;
  while(value%prime===0n) {
    value/=prime;
    valuation^=1;
  }
  if(prime===2n) {
    const unit=Number(mod(value,8n));
    return valuation|([3,7].includes(unit)?2:0)|([3,5].includes(unit)?4:0);
  }
  return valuation|(power(value,(prime-1n)/2n,prime)===1n?0:2);
}

function finiteField(cfg,prime) {
  const p=BigInt(prime), left=BigInt(cfg.p)%p, right=BigInt(cfg.q)%p;
  const A=mod(-left-right,p), B=left*right%p;
  function add(P,Q) {
    if(!P) return Q;
    if(!Q) return P;
    const [x,y]=P,[u,v]=Q;
    if(x===u && mod(y+v,p)===0n) return null;
    const numerator=x===u?3n*x*x+2n*A*x+B:v-y;
    const denominator=x===u?2n*y:u-x;
    const slope=mod(numerator*power(denominator,p-2n,p),p);
    const X=mod(slope*slope-A-x-u,p);
    return [X,mod(slope*(x-X)-y,p)];
  }
  function multiply(n,P) {
    let Q=null;
    while(n) {
      if(n%2n) Q=add(Q,P);
      P=add(P,P);
      n/=2n;
    }
    return Q;
  }
  let order=1;
  for(let x=0n;x<p;x++) {
    const value=mod(x*(x-left)*(x-right),p);
    order+=value===0n?1:power(value,(p-1n)/2n,p)===1n?2:0;
  }
  const generators=cfg.gens.map(([n,y,d])=>{
    n=BigInt(n);
    y=BigInt(y);
    d=BigInt(d);
    if(d%p===0n) return null;
    const inverse=power(d,p-2n,p);
    return [mod(n*inverse*inverse,p),mod(y*inverse**3n,p)];
  });
  return {order,generators,add,multiply};
}
function rankMod(rows,prime,width) {
  const p=BigInt(prime);
  rows=rows.map(row=>row.map(BigInt));
  let rank=0;
  for(let column=0;column<width;column++) {
    const pivot=rows.findIndex((row,index)=>index>=rank && row[column]!==0n);
    if(pivot<0) continue;
    [rows[rank],rows[pivot]]=[rows[pivot],rows[rank]];
    const inverse=power(rows[rank][column],p-2n,p);
    rows[rank]=rows[rank].map(value=>value*inverse%p);
    for(let index=rank+1;index<rows.length;index++) {
      const coefficient=rows[index][column];
      rows[index]=rows[index].map((value,j)=>mod(value-coefficient*rows[rank][j],p));
    }
    rank++;
  }
  return rank;
}
function checkReductions(row) {
  const cache=new Map();
  const field=prime=>{
    if(!cache.has(prime)) cache.set(prime,finiteField(row.cfg,prime));
    return cache.get(prime);
  };
  let torsion=0n;
  for(const [prime,order] of Object.entries(row.isogeny.torsionCounts)) {
    insist(field(Number(prime)).order===order,'torsion point count');
    torsion=gcd(torsion,BigInt(order));
  }
  insist(torsion===4n,'torsion order');
  for(const [degree,[prime,order,discriminant]] of Object.entries(row.isogeny.oddIsogenies)) {
    insist(field(prime).order===order,'isogeny point count');
    const l=BigInt(degree), trace=BigInt(prime+1-order);
    insist(mod(trace*trace-4n*BigInt(prime),l)===BigInt(discriminant),'Frobenius discriminant');
    insist(power(BigInt(discriminant),(l-1n)/2n,l)===l-1n,'irreducible odd representation');
  }
  const p=BigInt(row.cfg.p),q=BigInt(row.cfg.q);
  insist(squareRoot(p*q)**2n!==p*q && squareRoot(q*(q-p))**2n!==q*(q-p),'split neighbors');
  for(const [prime,probes] of Object.entries(row.saturation.sat)) {
    const l=BigInt(prime), characters=[];
    for(const probe of probes) {
      const data=field(probe.l);
      insist(data.order===probe.order,'saturation point count');
      insist(data.order%Number(l)===0 && data.order%Number(l*l)!==0,'simple prime divisor');
      const points=data.generators.map(P=>data.multiply(BigInt(data.order)/l,P));
      const generator=points.find(P=>P!==null);
      insist(generator,'nonzero character');
      const logs=new Map([['O',0]]);
      let P=null;
      for(let index=1;index<Number(l);index++) {
        P=data.add(P,generator);
        logs.set(P.join(','),index);
      }
      insist(logs.size===Number(l) && data.add(P,generator)===null,'cyclic character');
      const character=points.map(P=>logs.get(P?P.join(','):'O'));
      insist(JSON.stringify(character)===JSON.stringify(probe.row),'reduction character');
      characters.push(character);
    }
    insist(rankMod(characters,Number(l),row.cfg.gens.length)===row.cfg.gens.length,'odd saturation rank');
  }
}
function determinant(matrix) {
  const n=matrix.length;
  if(n===0) return 1n;
  const rows=matrix.map(row=>row.slice());
  let denominator=1n,sign=1n;
  for(let column=0;column<n-1;column++) {
    let pivot=column;
    while(pivot<n && rows[pivot][column]===0n) pivot++;
    if(pivot===n) return 0n;
    if(pivot!==column) {
      [rows[pivot],rows[column]]=[rows[column],rows[pivot]];
      sign=-sign;
    }
    const value=rows[column][column];
    for(let i=column+1;i<n;i++) for(let j=column+1;j<n;j++) {
      const numerator=rows[i][j]*value-rows[i][column]*rows[column][j];
      insist(numerator%denominator===0n,'integer determinant');
      rows[i][j]=numerator/denominator;
    }
    denominator=value;
  }
  return sign*rows[n-1][n-1];
}

function fraction(n,d=1n) {
  insist(d!==0n,'fraction denominator');
  if(d<0n) {
    n=-n;
    d=-d;
  }
  const common=gcd(n,d);
  return [n/common,d/common];
}
const fadd=(a,b)=>fraction(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const fneg=a=>[-a[0],a[1]];
const fsub=(a,b)=>fadd(a,fneg(b));
const fmul=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const fdiv=(a,b)=>fraction(a[0]*b[1],a[1]*b[0]);
const fequal=(a,b)=>a[0]*b[1]===a[1]*b[0];
function affineCurve(cfg) {
  const p=BigInt(cfg.p),q=BigInt(cfg.q),A=fraction(-p-q),B=fraction(p*q);
  function add(P,Q) {
    if(!P) return Q;
    if(!Q) return P;
    const [x,y]=P,[u,v]=Q;
    if(fequal(x,u) && fadd(y,v)[0]===0n) return null;
    const slope=fequal(x,u)?
      fdiv(fadd(fadd(fmul(fraction(3n),fmul(x,x)),fmul(fraction(2n),fmul(A,x))),B),fmul(fraction(2n),y)):
      fdiv(fsub(v,y),fsub(u,x));
    const X=fsub(fsub(fsub(fmul(slope,slope),A),x),u);
    return [X,fsub(fmul(slope,fsub(x,X)),y)];
  }
  function multiple(n,P) {
    if(n<0) {
      n=-n;
      P=[P[0],fneg(P[1])];
    }
    let Q=null;
    while(n) {
      if(n%2) Q=add(Q,P);
      P=add(P,P);
      n=Math.floor(n/2);
    }
    return Q;
  }
  const generators=cfg.gens.map(([n,y,d])=>{
    d=BigInt(d);
    return [fraction(BigInt(n),d*d),fraction(BigInt(y),d**3n)];
  });
  return {add,multiple,generators};
}

function refine(cfg){
 const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],retained=[],removed=[];
 function pow(a,n,l){let r=1n;a=(a%l+l)%l;while(n){if(n&1n)r=r*a%l;a=a*a%l;n>>=1n;}return r;}
 for(const prime of cfg.primes){
  const l=BigInt(prime),rs=roots.map(v=>v%l);let omit=false;
  if(prime!==2&&new Set(rs).size===2)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(rs[i]===rs[j]){
   const k=3-i-j;
   const residue=(roots[i]-roots[k])%l;
   if(pow(residue,(l-1n)/2n,l)===l-1n){omit=true;removed.push({prime,i,j,k,residue:String((residue+l)%l)});}
  }
  if(!omit)retained.push(prime);
 }
 return{retained,removed};
}
function minimumHeightFromFactors(cfg,refinedK,j,group) {
 const p=BigInt(cfg.p),q=BigInt(cfg.q),gap=q-p,K=BigInt(refinedK),mu=BigInt(j);
 const {gcd,sqrt}=group.makeCurve(cfg),cube=2n**((3000n*mu+692n)/693n)*K*q*q/(gap*gap);
 let low=0n,high=1n;
 while(high**3n<=cube)high*=2n;
 while(high-low>1n){const middle=(low+high)/2n;if(middle**3n<=cube)low=middle;else high=middle;}
 const maxN=low,maxD=Number(sqrt(maxN/q));
 if(maxD>200000)throw Error('denominator range');
 const {hh}=group.heights(cfg,true),records=[];
 const fixed=new Map();
 let remainder=gap;
 for(const l of cfg.primes){const prime=BigInt(l);let e=0;while(remainder%prime===0n){remainder/=prime;e++;}if(e)fixed.set(l,e);}
 if(remainder!==1n)throw Error('gap factors');
 const least=new Int32Array(maxD+1);
 for(let prime=2;prime<=maxD;prime++)if(!least[prime])for(let n=prime;n<=maxD;n+=prime)if(!least[n])least[n]=prime;
 let factorPairs=0,possible=0;
 for(let den=1;den<=maxD;den++){
  const d=BigInt(den),dd=d*d,F=gap*dd,factors=new Map(fixed);
  for(let n=den;n>1;){const l=least[n];n/=l;factors.set(l,(factors.get(l)||0)+2);}
  const pairs=[...factors],bound=sqrt(F);
  function visit(index,u){
   if(index<pairs.length){
    const [l,e]=pairs[index],prime=BigInt(l);
    for(let n=0;n<=e&&u<=bound;n++,u*=prime)visit(index+1,u);
    return;
   }
   factorPairs++;
   const v=F/u;
   if((v-u)%2n)return;
   const c=(v-u)/2n;
   if(!c)return;
   const n=q*dd+c*c;if(n>maxN)return;
   possible++;
   const a=sqrt(n);if(a*a!==n||gcd(a,d)!==1n)return;
   const b=(u+v)/2n;
   const P=[n,a*b*c,d],height=hh(P);
   records.push({n:String(n),den,lowerHeight:String(height[0]),upperHeight:String(height[1])});
  }
  visit(0,1n);
 }
 return {mu:j,K:String(K),maxN:String(maxN),maxD,factorPairs,possible,records,passed:records.every(r=>BigInt(r.lowerHeight)>500000n*mu)};
}

function verify(row) {
 const {cfg}=row,rank=cfg.gens.length;
 insist(rank===8,'rank-eight basis');
 const original=affineCurve({...cfg,gens:row.originalGenerators});
 insist(abs(determinant(row.transform.map(line=>line.map(BigInt))))===1n,'unimodular basis');
 for(let i=0;i<rank;i++) {
   let P=null;
   for(let j=0;j<rank;j++) P=original.add(P,original.multiple(row.transform[i][j],original.generators[j]));
   const [n,y,d]=cfg.gens[i].map(BigInt);
   insist(P && fequal(P[0],fraction(n,d*d)) && fequal(P[1],fraction(y,d**3n)),'transformed generator');
 }
 const isogeny=isogenyChecks(cfg);
 insist(JSON.stringify(isogeny)===JSON.stringify(row.isogeny),'isogeny and torsion probes');
 checkReductions(row);
 const refineResult=refine(cfg);
 insist(JSON.stringify(refineResult)===JSON.stringify(row.refinement),'excluded local primes');
 const p=BigInt(cfg.p),q=BigInt(cfg.q);
 let K=1n;
 for(const prime of refineResult.retained) {
   const l=BigInt(prime),vals=[p,q,q-p].map(gap=>{
    let power=0;
    while(gap%l===0n){gap/=l;power++;}
    return power;
   }).sort((a,b)=>a-b);
   const [low,,high]=vals;
   insist(high>0,'bad prime support');
   if(low){insist(high>low,'unequal-depth cluster');K*=l**BigInt(2*(high+low)+(prime===2?2:0));}
   else if(prime===2) K*=l**BigInt(2*high+2);
   else if(high>1) K*=l**BigInt(2*high);
 }
 const minimum=minimumHeightFromFactors(cfg,K,row.minimum.mu,{makeCurve,heights});
 insist(minimum.passed && JSON.stringify(minimum)===JSON.stringify(row.minimum),'complete factor enumeration');
 const gram=heights(cfg).box,bounds=constants(gram);
 insist(JSON.stringify(gram)===JSON.stringify(row.gram) && JSON.stringify(bounds)===JSON.stringify(row.constants),'canonical Gram matrix');
 const s=BigInt(bounds.scale),j=BigInt(minimum.mu),U=BigInt(bounds.upperDet),b=BigInt(row.saturation.b);
 insist(b*b*s**8n*314n**8n*j**8n>1920n**2n*8n**8n*U*100n**8n,'strict Blichfeldt index bound');
 for(let l=3;l<=Number(b);l+=2) {
   let isPrime=true;
   for(let k=3;k*k<=l;k+=2)if(l%k===0)isPrime=false;
   if(isPrime)insist(row.saturation.sat[l]?.length===8,'all odd index primes');
 }
 insist(q<1000000000000n && 9n*484n*q<=1000000n*49n*(q-p),'rank-eight logarithm parameters');
 insist(bounds.lambdaNum*1000>=bounds.scale,'height eigenvalue');
 for(const [i,j,l,u]of gram) if(i===j)insist(4*u<=1000000000,'doubled generator height');
 return {abc:cfg.abc,rank,indexBound:Number(b),minimumEighths:minimum.mu,checkedFactorPairs:minimum.factorPairs,
   reductionCharacters:Object.values(row.saturation.sat).reduce((total,list)=>total+list.length,0),
   lambdaNumerator:bounds.lambdaNum,lambdaDenominator:bounds.scale};
}
const packet=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
for(const row of packet.rows) console.log(JSON.stringify(verify(row)));
