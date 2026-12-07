import {readFileSync} from 'node:fs';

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
function verifyPhaseByMerge(log,phase){
 const rank=log.rank,split=rank/2,m=phase.input,Q=BigInt(phase.grid),T=10n**BigInt(log.precision),width=2*m+1;
 if(!Number.isInteger(split)||Q!==(1n<<62n))throw Error('period checking domain');
 const weights=log.absoluteDoubledAngles.map(([lo,hi],i)=>{const a=BigInt(lo)*Q/T,b=BigInt(hi)*Q/T;if(a!==b)throw Error('uncertain grid');return BigInt(log.signs[i])*a;});
 const reduce=a=>((a%Q)+Q)%Q;
 function table(start,end,sign){
  let values=new BigUint64Array([0n]);
  for(let i=start;i<end;i++){
   const next=new BigUint64Array(values.length*width),step=sign*weights[i];let offset=0;
   for(let k=-m;k<=m;k++){
    const residue=reduce(BigInt(k)*step);
    for(let j=0;j<values.length;j++){const n=values[j]+residue;next[offset++]=n<Q?n:n-Q;}
   }
   values=next;
  }
  values.sort();
  if(values[0]!==0n||values[1]===0n)throw Error('nonzero half-word has zero residue');
  return values;
 }
 const left=table(0,split,1n),right=table(split,rank,-1n);
 let best=Q,j=0;
 function compare(a,b){
  if(a===0n&&b===0n)return;
  const delta=a>b?a-b:b-a,d=delta<Q-delta?delta:Q-delta;
  if(d<best)best=d;
 }
 for(const target of left){
  while(j+1<right.length&&right[j+1]<=target)j++;
  compare(target,right[j]);
  if(j+1<right.length)compare(target,right[j+1]);
 }
 compare(left[0],right[right.length-1]);compare(left[left.length-1],right[0]);
 const witness=reduce(phase.witness.reduce((a,k,i)=>a+BigInt(k)*weights[i],0n));
 if((witness<Q-witness?witness:Q-witness)!==best||String(best)!==phase.minDistance)throw Error('independent nearest residue');
 if(String(best-BigInt(rank*m))!==phase.lower)throw Error('phase floor allowance');
 return{input:m,perSide:left.length,minimum:String(best)};
}
function checkLattices(row) {
  const log=row.logarithms, rank=row.cfg.gens.length, dimension=rank+1;
  const T=10n**BigInt(log.precision), D=BigInt(log.inversePeriodCeiling);
  const q=BigInt(row.cfg.q), p=BigInt(row.cfg.p);
  const plus=BigInt(((1n+p*q)**2n).toString(2).length)+4n;
  const cap=z=>Number(squareRoot((4164n*BigInt(z.toString(2).length)+1000n*plus)*
    BigInt(row.constants.scale)/(6000n*BigInt(row.constants.lambdaNum))));
  insist(D===(T+BigInt(log.realPeriod[0])-1n)/BigInt(log.realPeriod[0]),'inverse period');
  insist(3n*10n**60n*4n**162n*10n**256n*1000n**9n<10n**442n,'initial logarithmic constant');
  insist(10n**700n>10n**447n*807n**11n,'initial coefficient ceiling');
  let bound=null;
  for(const tier of log.tiers) {
    const C=10n**BigInt(tier.scaleDigits),H=10n**BigInt(tier.heightDigits);
    if(bound!==null) insist(BigInt(bound)<=H,'lattice input bound');
    const weights=log.absoluteDoubledAngles.map(([low,high])=>{
      const a=BigInt(low)*C/T,b=BigInt(high)*C/T;
      insist(a===b,'interval lattice floor');
      return a;
    });
    insist(JSON.stringify(weights.map(String))===JSON.stringify(tier.weights),'lattice weights');
    const transform=tier.matrix.map(row=>row.map(BigInt));
    insist(abs(determinant(transform))===1n,'unimodular lattice matrix');
    const lattice=transform.map(vector=>[
      ...vector.slice(0,rank),
      vector.slice(0,rank).reduce((sum,value,index)=>sum+value*weights[index],0n)+vector[rank]*C
    ]);
    const gram=lattice.map(a=>lattice.map(b=>a.reduce((sum,value,index)=>sum+value*b[index],0n)));
    let previous=1n;
    for(let size=1;size<=dimension;size++) {
      const value=determinant(gram.slice(0,size).map(row=>row.slice(0,size)));
      insist(value>BigInt(dimension*dimension+dimension-1)*H*H*previous,'Gram-Schmidt certificate');
      previous=value;
    }
    const z=q+(2n*D*C/H)**2n;
    insist(String(z)===tier.zBound && cap(z)===tier.coefficientBound,'lattice output bound');
    bound=tier.coefficientBound;
  }
  for(const phase of log.phases) {
    insist(phase.input===bound,'phase input');
    verifyPhaseByMerge(log,phase);
    const grid=BigInt(phase.grid),lower=BigInt(phase.lower);
    const z=q+(2n*D*grid)**2n/(lower*lower)+1n;
    insist(lower>0n && String(z)===phase.zBound && cap(z)===phase.coefficientBound,'finite coefficient bound');
    if(phase.coefficientBound<bound) bound=phase.coefficientBound;
  }
  insist(bound===log.coefficientBound,'final coefficient bound');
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
function canonicalModels(models) {
  return models.map(model=>({
    abc:model.abc,
    origin:model.origin,
    marks:model.marks.slice().sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)
  })).sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
}
function checkOrigins(row) {
  const proofs=new Map(row.primeProofs),proved=new Set();
  function prime(n) {
    if(proved.has(String(n))) return;
    insist(n>=2n,'positive prime');
    if(n<4000000n) {
      for(let trial=2n;trial*trial<=n;trial++) insist(n%trial!==0n,'small prime');
    } else {
      const proof=proofs.get(String(n));
      insist(proof && proof.length>0,'prime certificate');
      let product=1n;
      for(const [factor,exponent,witness] of proof) {
        const p=BigInt(factor),a=BigInt(witness);
        prime(p);
        product*=p**BigInt(exponent);
        insist(power(a,n-1n,n)===1n,'Lucas power');
        insist(gcd(power(a,(n-1n)/p,n)-1n,n)===1n,'Lucas coprimality');
      }
      insist(product===n-1n,'complete predecessor factorization');
    }
    proved.add(String(n));
  }
  function factorization(data,value) {
    let product=1n;
    const seen=new Set();
    for(const [base,exponent] of data) {
      const p=BigInt(base);
      insist(Number.isInteger(exponent) && exponent>0 && !seen.has(base),'factor exponent');
      seen.add(base);
      prime(p);
      product*=p**BigInt(exponent);
    }
    insist(product===value,'complete integer factorization');
  }
  const curve=affineCurve(row.cfg),p=BigInt(row.cfg.p),q=BigInt(row.cfg.q),roots=[0n,p,q];
  const models=new Map(),counts={divisors:0,possible:0,integral:0,squares:0};
  insist(row.factorizations.length===row.scan.eligible.length,'coordinate factor count');
  for(let index=0;index<row.scan.eligible.length;index++) {
    const [word,t,n0,d0]=row.scan.eligible[index],n=BigInt(n0),d=BigInt(d0);
    let point=null;
    for(let j=0;j<row.cfg.gens.length;j++) point=curve.add(point,curve.multiple(word[j],curve.generators[j]));
    if(t>=0) point=curve.add(point,[fraction(roots[t]),fraction(0n)]);
    insist(point && fequal(point[0],fraction(n,d)),'independent affine word');
    const right=roots.reduce((value,root)=>fmul(value,fsub(point[0],fraction(root))),fraction(1n));
    insist(fequal(fmul(point[1],point[1]),right),'independent elliptic equation');
    const facts=row.factorizations[index];
    insist(facts.coordinate[0]===n0 && facts.coordinate[1]===d0,'factor coordinate');
    factorization(facts.n,n);
    factorization(facts.nMinusPD,n-p*d);
    const factors=new Map();
    for(const [base,exponent] of [...facts.n,...facts.nMinusPD]) factors.set(base,(factors.get(base)||0)+exponent);
    const list=[...factors].reverse();
    function divisor(index,value) {
      if(index<list.length) {
        const [base,exponent]=list[index],p=BigInt(base);
        let power=1n;
        for(let e=0;e<=exponent;e++) {
          divisor(index+1,value*power);
          power*=p;
        }
        return;
      }
      counts.divisors++;
      if(value>=n || (n-value)%(p*d)!==0n) return;
      const first=(n-value)/(p*d);
      if(first<2n || first*q*d>=n) return;
      counts.possible++;
      const secondNumerator=first*(n-p*d),thirdNumerator=first*(n-q*d),thirdDenominator=n-first*q*d;
      if(secondNumerator%value || thirdNumerator%thirdDenominator) return;
      counts.integral++;
      const second=secondNumerator/value,third=thirdNumerator/thirdDenominator;
      const square=first*second*third,y=squareRoot(square);
      if(y*y!==square) return;
      counts.squares++;
      const x=gcd(gcd(first-1n,second-1n),third-1n),abc=[first-1n,second-1n,third-1n].map(value=>value/x);
      insist(0n<abc[0] && abc[0]<abc[1] && abc[1]<abc[2],'positive coefficient order');
      insist(gcd(gcd(abc[0],abc[1]),abc[2])===1n,'primitive model');
      insist(abc.reduce((value,a)=>value*(1n+a*x),1n)===y*y,'direct marked product');
      const key=abc.join(','),origin=fraction(n,first*d).map(String);
      if(!models.has(key)) models.set(key,{abc:abc.map(String),origin,marks:[]});
      const model=models.get(key);
      insist(JSON.stringify(model.origin)===JSON.stringify(origin),'unique origin');
      model.marks.push([String(x),String(y)]);
    }
    divisor(0,1n);
  }
  for(const key of Object.keys(counts)) insist(counts[key]===row.charts[key],'origin count '+key);
  insist(JSON.stringify(canonicalModels([...models.values()]))===JSON.stringify(canonicalModels(row.charts.models)),'all origins');
  return counts;
}


const packet=JSON.parse(readFileSync(new URL('all-charts.json',import.meta.url),'utf8'));
for(const row of packet.rows) {
  checkLattices(row);
  const counts=checkOrigins(row);
  console.log(JSON.stringify({abc:row.cfg.abc,cap:row.logarithms.coefficientBound,
    eligible:row.scan.eligible.length,...counts}));
}
