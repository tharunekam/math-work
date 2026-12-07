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
function checkDescent(row) {
  const cfg=row.cfg, roots=[0n,BigInt(cfg.p),BigInt(cfg.q)];
  const labels=[-1n,...cfg.primes.map(BigInt)], width=labels.length;
  const constraints=[1];
  for(const local of row.selmer.local) {
    const prime=BigInt(local.p), bits=prime===2n?3:2;
    const values=[];
    for(const [n,d,expected] of local.witnesses) {
      const classes=coordinates(BigInt(n),BigInt(d),roots).map(value=>localClass(value,prime));
      insist((classes[0]^classes[1]^classes[2])===0,'local point condition');
      const value=classes[0]|(classes[1]<<bits);
      insist(value===expected,'local witness');
      values.push(value);
    }
    const image=binarySpan(values);
    insist(image.size===(prime===2n?8:4),'full local image');
    insist([...image].every(value=>local.image.includes(value)),'local image data');
    const columns=labels.map(value=>localClass(value,prime));
    columns.push(...columns.map(value=>value<<bits));
    for(let dual=1;dual<(1<<(2*bits));dual++) {
      if([...image].some(value=>parity(value&dual))) continue;
      let constraint=0;
      for(let index=0;index<columns.length;index++) constraint|=parity(columns[index]&dual)<<index;
      if(constraint) constraints.push(constraint);
    }
  }
  insist(2*width-binaryRank(constraints,2*width)-2===cfg.gens.length,'Selmer upper bound');
  function globalClass(value) {
    let result=value<0n?1:0;
    value=abs(value);
    for(let index=1;index<labels.length;index++) {
      while(value%labels[index]===0n) {
        value/=labels[index];
        result^=1<<index;
      }
    }
    insist(squareRoot(value)**2n===value,'global square support');
    return result;
  }
  const points=[...roots.slice(0,2).map(root=>[String(root),'0','1']),...cfg.gens];
  const images=points.map(([n,y,d])=>{
    const values=coordinates(BigInt(n),BigInt(d),roots);
    return globalClass(values[0])|(globalClass(values[1])<<width);
  });
  insist(JSON.stringify(images)===JSON.stringify(row.kummer),'global Kummer images');
  insist(binarySpan(images).size===2**(cfg.gens.length+2),'rank and even saturation');
  insist(squareRoot(roots[2])**2n!==roots[2] || squareRoot(roots[2]-roots[1])**2n!==roots[2]-roots[1],'zero-parity torsion check');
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
function checkLattices(row) {
  const log=row.logarithms, rank=row.cfg.gens.length, dimension=rank+1;
  const T=10n**BigInt(log.precision), D=BigInt(log.inversePeriodCeiling);
  const q=BigInt(row.cfg.q), p=BigInt(row.cfg.p);
  const plus=BigInt(((1n+p*q)**2n).toString(2).length)+4n;
  const cap=z=>Number(squareRoot((4164n*BigInt(z.toString(2).length)+1000n*plus)*
    BigInt(row.constants.scale)/(6000n*BigInt(row.constants.lambdaNum))));
  insist(D===(T+BigInt(log.realPeriod[0])-1n)/BigInt(log.realPeriod[0]),'inverse period');
  insist(3n*10n**160n*42n**98n*8n**174n*1000n**7n<10n**502n,'initial logarithmic constant');
  insist(10n**700n>10n**506n*807n**9n,'initial coefficient ceiling');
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
  const Q=10n**30n, weights=log.absoluteDoubledAngles.map(([low,high],index)=>{
    const a=BigInt(low)*Q/T,b=BigInt(high)*Q/T;
    insist(a===b,'finite interval floor');
    return BigInt(log.signs[index])*a;
  });
  for(const phase of log.phases) {
    insist(phase.input===bound,'finite input bound');
    let best=Q;
    const m=phase.input,word=Array(rank).fill(0);
    function visit(index,sum) {
      if(index===rank) {
        if(word.every(value=>value===0)) return;
        const residue=mod(sum,Q),distance=residue<Q-residue?residue:Q-residue;
        if(distance<best) best=distance;
        return;
      }
      for(let value=-m;value<=m;value++) {
        word[index]=value;
        visit(index+1,sum+BigInt(value)*weights[index]);
      }
    }
    visit(0,0n);
    insist(String(best)===phase.minDistance,'exhaustive finite period distance');
    const witness=mod(phase.witness.reduce((sum,value,index)=>sum+BigInt(value)*weights[index],0n),Q);
    insist((witness<Q-witness?witness:Q-witness)===best,'finite distance witness');
    const lower=best-BigInt(rank*m),z=q+(2n*D*Q)**2n/(lower*lower)+1n;
    insist(lower>0n && String(lower)===phase.lower && String(z)===phase.zBound,'finite lower bound');
    insist(cap(z)===phase.coefficientBound,'finite coefficient bound');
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

function checkHeightAndIndex(row) {
  const cfg=row.cfg,rank=cfg.gens.length,p=BigInt(cfg.p),q=BigInt(cfg.q);
  const roots=[0n,p,q],retained=[],removed=[];
  for(const prime of cfg.primes) {
    const l=BigInt(prime),residues=roots.map(root=>mod(root,l));
    let pair=null;
    if(prime!==2 && !(residues[0]===residues[1] && residues[1]===residues[2])) {
      for(let i=0;i<3;i++) for(let j=i+1;j<3;j++) if(residues[i]===residues[j]) pair=[i,j];
    }
    if(pair) {
      const third=3-pair[0]-pair[1],difference=mod(roots[pair[0]]-roots[third],l);
      if(power(difference,(l-1n)/2n,l)===l-1n) {
        removed.push({prime,pair,third,difference:String(difference)});
        continue;
      }
    }
    retained.push(prime);
  }
  insist(JSON.stringify({removed,retained})===JSON.stringify(row.refinement),'local duplication exclusions');
  const bitLength=value=>BigInt(abs(value).toString(2).length);
  const Cminus=bitLength(256n*(p*q*(q-p))**4n)+2n*bitLength(q);
  const Cplus=bitLength((1n+p*q)**2n)+4n;
  function heightInterval(point) {
    let [numerator,denominator]=point[0];
    for(let step=0;step<6;step++) {
      const F=(numerator*numerator-p*q*denominator*denominator)**2n;
      const G=4n*numerator*denominator*(numerator-p*denominator)*(numerator-q*denominator);
      insist(G!==0n,'nontorsion height point');
      const divisor=gcd(F,G);
      numerator=F/divisor;
      denominator=G/divisor;
      if(denominator<0n) {
        numerator=-numerator;
        denominator=-denominator;
      }
    }
    const size=bitLength(abs(numerator)>denominator?abs(numerator):denominator);
    const lower=((size-1n)*3n*69314718n-Cminus*100000000n)*1000000n/2457600000000n-1n;
    const upper=(size*3n*69314719n+Cplus*100000000n)*1000000n/2457600000000n+1n;
    return [lower,upper];
  }
  const curve=affineCurve(cfg),ranges=curve.generators.map(heightInterval),gram=[];
  for(let i=0;i<rank;i++) for(let j=i;j<rank;j++) {
    if(i===j) gram.push([i,j,...ranges[i].map(Number)]);
    else {
      const sum=heightInterval(curve.add(curve.generators[i],curve.generators[j]));
      gram.push([i,j,Number((sum[0]-ranges[i][1]-ranges[j][1])/2n-1n),
        Number((sum[1]-ranges[i][0]-ranges[j][0])/2n+1n)]);
    }
  }
  insist(JSON.stringify(gram)===JSON.stringify(row.gram),'independent canonical Gram intervals');
  const S=Array.from({length:rank},()=>Array(rank)),errors=Array(rank).fill(0n);
  for(const [i,j,low,high] of gram) {
    S[i][j]=S[j][i]=BigInt(low+high);
    errors[i]+=BigInt(high-low);
    if(i!==j) errors[j]+=BigInt(high-low);
  }
  const radius=errors.reduce((a,b)=>a>b?a:b,0n);
  insist(String(radius)===row.constants.rad,'Gram interval radius');
  const scale=BigInt(row.constants.scale),lambda=BigInt(row.constants.lambdaNum);
  insist(scale===2000000n && lambda*1000n>=scale,'uniform positive eigenvalue');
  const low=S.map((line,i)=>line.map((value,j)=>value-(i===j?radius+lambda:0n)));
  for(let size=1;size<=rank;size++) insist(determinant(low.slice(0,size).map(line=>line.slice(0,size)))>0n,'Gram eigenvalue certificate');
  const high=S.map((line,i)=>line.map((value,j)=>value+(i===j?radius:0n)));
  const upperDet=determinant(high);
  insist(String(upperDet)===row.constants.upperDet,'Gram determinant upper bound');
  insist(rank>=3 && rank<=5 && q<230000000n,'effective logarithm range');
  insist(9n*484n*q<=1000000n*49n*(q-p),'period-area bound');
  for(const [i,j,low,high] of gram) if(i===j) insist(4*high<=1000000000,'doubled height bound');

  let K=1n;
  for(const prime of retained) {
    const l=BigInt(prime),valuations=[p,q,q-p].map(gap=>{
      let value=0;
      while(gap%l===0n) {gap/=l;value++;}
      return value;
    }).sort((a,b)=>a-b);
    const [least,,greatest]=valuations;
    insist(greatest>0,'duplication prime support');
    if(least>0) {
      insist(greatest>least,'unequal-depth cluster');
      K*=l**BigInt(2*(greatest+least)+(prime===2?2:0));
    } else if(prime===2) K*=l**BigInt(2*greatest+2);
    else if(greatest>1) K*=l**BigInt(2*greatest);
  }
  const mu=BigInt(row.minimum.mu),exponent=(3000n*mu+692n)/693n;
  const cubeBound=2n**exponent*K*q*q/(q-p)**2n;
  let maxN=0n,upper=1n;
  while(upper**3n<=cubeBound) upper*=2n;
  while(upper-maxN>1n) {
    const middle=(upper+maxN)/2n;
    if(middle**3n<=cubeBound) maxN=middle;
    else upper=middle;
  }
  const maxD=squareRoot(maxN/q),maxU=squareRoot(maxN);
  insist(String(K)===row.minimum.m.K && String(maxN)===row.minimum.m.maxN && String(maxD)===row.minimum.m.maxD,'minimum-height search bounds');
  insist(maxN<9007199254740992n,'exact numeric enumeration range');
  const moduli=[64,63,65],residues=moduli.map(modulus=>{
    const table=new Uint8Array(modulus);
    for(let value=0;value<modulus;value++) table[value*value%modulus]=1;
    return table;
  });
  let pairs=0;
  const records=[],np=Number(p),nq=Number(q);
  for(let d=1;d<=Number(maxD);d++) {
    const dd=d*d,start=Number(squareRoot(q*BigInt(dd)))+1;
    for(let a=start;a<=Number(maxU);a++) {
      pairs++;
      const n=a*a,left=n-np*dd,right=n-nq*dd;
      if(moduli.some((modulus,index)=>!residues[index][left%modulus] || !residues[index][right%modulus])) continue;
      const b=squareRoot(BigInt(left)),c=squareRoot(BigInt(right));
      if(b*b!==BigInt(left) || c*c!==BigInt(right) || gcd(BigInt(a),BigInt(d))!==1n) continue;
      const point=[fraction(BigInt(n),BigInt(dd)),fraction(BigInt(a)*b*c,BigInt(d)**3n)];
      const range=heightInterval(point);
      insist(range[0]>500000n*mu,'strict minimum canonical height');
      records.push({abscissa:[n,dd],lowerHeight:String(range[0])});
    }
  }
  insist(pairs===row.minimum.m.pairs && JSON.stringify(records)===JSON.stringify(row.minimum.m.records),'complete independent double enumeration');
  const ballConstants={3:[6n,1n],4:[32n,2n],5:[60n,2n]};
  const [denominator,piExponent]=ballConstants[rank],r=BigInt(rank),bound=BigInt(row.saturation.b);
  insist(bound*bound*scale**r*314n**(2n*piExponent)*mu**r>
    denominator**2n*8n**r*upperDet*100n**(2n*piExponent),'strict lattice index bound');
  for(let prime=3;prime<=Number(bound);prime+=2) {
    let isPrime=true;
    for(let divisor=3;divisor*divisor<=prime;divisor+=2) if(prime%divisor===0) isPrime=false;
    if(isPrime) insist(row.saturation.sat[prime]?.length===rank,'complete odd index range');
  }
}

function verifyIndependent(row) {
  checkDescent(row);
  checkReductions(row);
  checkHeightAndIndex(row);
  checkLattices(row);
  const counts=checkOrigins(row);
  return {abc:row.cfg.abc,rank:row.cfg.gens.length,eligibleCoordinates:row.scan.eligible.length,...counts};
}

const packet=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
for(const row of packet.rows) console.log(JSON.stringify(verifyIndependent(row)));
