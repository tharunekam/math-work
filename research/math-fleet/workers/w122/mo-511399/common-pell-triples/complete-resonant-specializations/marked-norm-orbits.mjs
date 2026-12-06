import { factor, inv, powmod, root } from '../../projective-grids/complete-three-fibers.mjs';
import { congruenceLines } from '../../projective-grids/balanced-pell-orbits.mjs';
import { primeTable, primeCondition, filterOrbits, exponentBound } from '../../projective-grids/single-orbit-exponent-sieve.mjs';

export function necessaryLines(abc, squarefree, D, K) {
  let lines = congruenceLines(D, BigInt(K)).map(([m,z]) =>
    ({m:Number(m), z:Number(z), g:K/Number(root(m))}));
  const stages = [];
  for (const [p,e] of factor(K)) {
    const modulus = p**(2*e+2) <= 500000 ? p**(2*e+2) : p**(2*e);
    if (modulus > 500000 || D % BigInt(p) === 0n) continue;
    const big = BigInt(modulus);
    const roots = new Map();
    for (let v=0; v<modulus; v++) {
      const square = v*v % modulus;
      if (!roots.has(square)) roots.set(square,[]);
      roots.get(square).push(v);
    }
    const a=abc.map(n=>n%modulus);
    const d=squarefree.map(n=>Number(BigInt(n)%big));
    const inverse=Number(inv(D%big,big));
    const positive=v=>(v%modulus+modulus)%modulus;
    const gparts=lines.map(({g})=>{
      let part=1;
      while(g%(part*p)===0) part*=p;
      return part;
    });
    const good=lines.map(()=>false);
    let admissible=0;
    for(let x=0; x<modulus; x++){
      if(!a.every((coefficient,i)=>roots.has(positive((1+coefficient*x)%modulus*d[i])))) continue;
      admissible++;
      const h=positive(2*(a[0]*a[1]%modulus)*x+a[0]+a[1]);
      const radicand=positive(positive(h*h-K*K)*inverse);
      for(const v of roots.get(radicand)??[]){
        lines.forEach(({z},i)=>{
          const g=gparts[i], congruence=p**(2*e)/g;
          if(h%g===0 && v%g===0 && (h%(p*g)!==0 || v%(p*g)!==0) &&
             (h-(z%congruence)*v)%congruence===0) good[i]=true;
        });
      }
    }
    const before=lines.length;
    lines=lines.filter((line,i)=>good[i]);
    stages.push({p,e,modulus,admissible,before,after:lines.length});
  }
  return {lines,stages};
}

export function periodLength(D,limit) {
  const s=Number(root(D));
  if(s>=2**44) throw Error('Out of range for exact recurrence');
  let p=s, q=Number(D-BigInt(s)**2n), previous=1;
  if(q===0) throw Error('Square radicand');
  for(let length=1; length<=limit; length++){
    if(q===1) return length;
    const quotient=Math.floor((s+p)/q);
    const nextP=quotient*q-p, nextQ=previous+quotient*(p-nextP);
    if(nextQ<=0 || nextQ>2*s+1 || !Number.isSafeInteger(nextQ)) throw Error('Invalid complete denominator');
    previous=q; p=nextP; q=nextQ;
  }
  throw Error('Period exceeds declared limit');
}

export function choosePrimes(D,cap=65000,stages=620,count=12) {
  const {smallest,primes}=primeTable(cap);
  const selected=new Set(), options=[];
  for(const p of primes){
    if(p===2 || D%BigInt(p)===0n) continue;
    const P=BigInt(p);
    const character=powmod(D%P,(P-1n)/2n,P)===1n?1:-1;
    const n=p-character;
    let t=n,largest=1;
    while(t>1){
      const q=smallest[t];
      let power=1;
      while(t%q===0){t/=q;power*=q;}
      largest=Math.max(largest,power);
    }
    options.push({p,n,largest});
    if(p<=400) selected.add(p);
  }
  for(const q of primes){
    if(q>stages) break;
    for(let power=q;power<=stages;power*=q){
      if(power<4) continue;
      const candidates=options.filter(v=>v.n%power===0 && v.largest<=Math.max(13,power));
      candidates.sort((a,b)=>a.n-b.n);
      for(const {p} of candidates.slice(0,count)) selected.add(p);
    }
  }
  return [...selected].sort((a,b)=>a-b);
}

export function modularUnit(D,period,primes) {
  const s=Number(root(D));
  if(s>=2**44 || period%2) throw Error('Expected an even period in the exact range');
  const M=primes.reduce((v,p)=>v*BigInt(p),1n);
  const id=()=>[1n,0n,0n,1n];
  const multiply=([a,b,c,d],[e,f,g,h])=>[(a*e+b*g)%M,(a*f+b*h)%M,(c*e+d*g)%M,(c*f+d*h)%M];
  const levels=[];
  let a=1,b=0,c=0,d=1,used=0;
  function flush(){
    if(!used) return;
    let block=[a,b,c,d].map(BigInt), i=0;
    while(levels[i]){block=multiply(levels[i],block);levels[i++]=null;}
    levels[i]=block;
    a=1;b=0;c=0;d=1;used=0;
  }
  let shift=s,den=Number(D-BigInt(s)**2n),last=1,center;
  for(let i=1;i<=period/2;i++){
    const digit=Math.floor((s+shift)/den);
    if(i===period/2){center=digit;break;}
    if(Math.max(a,c)*digit+Math.max(b,d)>2**45) flush();
    [a,b,c,d]=[a*digit+b,a,c*digit+d,c];
    used++;
    const next=digit*den-shift, newDen=last+digit*(shift-next);
    last=den;shift=next;den=newDen;
  }
  flush();
  let half=id();
  for(let i=levels.length-1;i>=0;i--) if(levels[i]) half=multiply(half,levels[i]);
  const transpose=[half[0],half[2],half[1],half[3]];
  const middle=[BigInt(center),1n,1n,0n];
  const full=multiply(multiply(multiply([BigInt(s),1n,1n,0n],half),middle),transpose);
  const [P,,Q]=full;
  if((P*P-D*Q*Q-1n)%M!==0n) throw Error('Failed modular norm-one identity');
  return {P,Q,M};
}

export function markedOrbit(abc,ds,fields,H,V,primes,unit,stageLimit=620){
  const {P,Q,M}=unit, bound=exponentBound(fields,0,abc)+2n;
  const table=primeTable(Math.max(...primes)), stages=Array.from({length:stageLimit+1},()=>[]), all=[];
  const D=BigInt(fields[0]);
  for(const p of primes){
    const q=primeCondition(p,{P,Q},D,BigInt(abc[0]),BigInt(abc[1]),abc,ds,table.smallest);
    if(!q) continue;
    all.push(q);
    if(q.stage<=stageLimit) stages[q.stage].push(q);
  }
  const rows=[{u:H,v:V,ns:[0n]},{u:H,v:M-V,ns:[0n]}];
  let modulus=1n, work=0, last=0, largest=2;
  for(let stage=1;stage<=stageLimit;stage++){
    const p=stage===1?1:table.smallest[stage];
    let k=stage;
    while(k>1 && k%p===0) k/=p;
    if(stage>1 && k===1){
      const previous=modulus;
      modulus*=BigInt(p);
      for(const r of rows){
        if(r.ns.length*p>800000) throw Error('Exponent class budget exceeded');
        const next=[];
        for(const n of r.ns) for(let j=0;j<p;j++){
          const value=n+previous*BigInt(j);
          if(value<bound) next.push(value);
        }
        r.ns=next;
      }
    }
    for(const condition of stages[stage]) work+=filterOrbits(rows,condition);
    largest=Math.max(largest,...rows.map(r=>r.ns.length));
    last=stage;
    if(modulus>=bound) break;
  }
  if(modulus<bound) throw Error('Inadequate final modulus');
  for(const condition of all) work+=filterOrbits(rows,condition);
  const indices=rows.map(r=>r.ns.map(String));
  if(indices.some(r=>r.length!==1 || r[0]!=='0')) throw Error('Additional exponent remains');
  return {stage:last,indexBound:String(bound),indexModulus:String(modulus),maxAfterStage:largest,work,indices,sources:[String(H),String(V)]};
}
