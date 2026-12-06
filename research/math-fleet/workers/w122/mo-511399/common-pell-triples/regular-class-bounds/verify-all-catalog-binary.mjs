import {readFileSync} from 'node:fs';

function primeTools(limit) {
  const spf = new Int32Array(limit+2), primes = [];
  for(let p=2;p<spf.length;p++) {
    if(spf[p]) continue;
    primes.push(p); spf[p]=p;
    if(p*p<spf.length) for(let q=p*p;q<spf.length;q+=p) if(!spf[q]) spf[q]=p;
  }
  function factors(n) {
    const result=[];
    while(n>1){const p=spf[n];let e=0;while(n%p===0){n/=p;e++}result.push([p,e]);}
    return result;
  }
  return {spf,primes,factors};
}

function finiteModel({parameters}) {
  const {m,T,g,A,E,j}=parameters, H=BigInt(m), G=BigInt(g);
  const av=BigInt(A),ev=BigInt(E),a=G*av,b=G*ev,N=1n+2n*H*ev;
  let P=1n,Q=1n;
  for(let s=0;s>j;s--) [P,Q]=[N*P-a*Q,N*Q-b*P];
  const u=(P*P-1n)/a,w=N*u+P*Q,C=(a+b+2n*(N+1n)*w)/G;
  const ratio=3n*BigInt(C.toString().length);
  const hInt=BigInt(Math.sqrt(m)), B=(H-1n)/2n;
  const beta0=2n*H*C+1n,beta1=2n*hInt*(B*P+hInt*Q);
  if(beta0*beta0-av*C*beta1*beta1!==1n)throw Error('Incorrect explicit AC unit');
  return {h:Math.sqrt(m),T,A:av,E:ev,C,N,a,j,bound:10n**21n*ratio**4n};
}

function necessary(p,model,factors,maxStage) {
  const bp=BigInt(p),mod=x=>(x%p+p)%p;
  const A=Number(model.A%bp),a=Number(model.a%bp),N=Number(model.N%bp),C=Number(model.C%bp);
  const D=mod(N*N-1);
  if(!A||!D||!C) return null;
  function power(x,n){let v=1;while(n){if(n&1)v=v*x%p;x=x*x%p;n>>=1}return v}
  function product(x,y) {
    return [(x[0]*y[0]+(x[1]*y[1]%p)*D)%p,(x[0]*y[1]+x[1]*y[0])%p];
  }
  const powers=[[N,1]];
  for(let i=2;i<=p+1;i*=2) powers.push(product(powers.at(-1),powers.at(-1)));
  function unit(n){
    let x=[1,0];
    for(let i=0;n;i++,n>>=1) if(n&1) x=product(x,powers[i]);
    return x;
  }
  let order=p-(power(D,(p-1)/2)===1?1:-1);
  for(const [l,e] of factors(order)) for(let j=0;j<e;j++){
    const v=unit(order/l);
    if(v[0]!==1||v[1]!==0) break;
    order/=l;
  }
  const stage=Math.max(1,...factors(order).map(([l,e])=>l**e));
  if(stage>maxStage) return null;
  const coefficient=C*power(A,p-2)%p, cache=new Map();
  function good(r) {
    let ok=cache.get(r);
    if(ok!==undefined) return ok;
    const [x,y]=unit(r),P=(x+a*y)%p;
    ok=power(mod(1+coefficient*mod(P*P-1)),(p-1)/2)!==p-1;
    cache.set(r,ok);return ok;
  }
  if(![0,model.j,model.j+1].every(s=>good((s%order+order)%order)))throw Error('Known residue failed');
  return {p,order,stage,good};
}

function proveModel(model,table,stageLimit) {
  const stages=Array.from({length:stageLimit+1},()=>[]);
  for(const p of table.primes) {
    if(p===2||p>table.spf.length-2)continue;
    const condition=necessary(p,model,table.factors,stageLimit);
    if(condition)stages[condition.stage].push(condition);
  }
  const {bound,j}=model;
  let ms=1n,residues=[0n],max=0,work=0;const audit=[];
  const known=[0n,BigInt(j),BigInt(j+1)];
  const same=(xs,ys)=>xs.length===ys.size&&xs.every(x=>ys.has(x));
  for(let stage=1;stage<=stageLimit;stage++) {
    if(stage>1&&table.factors(stage).length===1) {
      const p=table.spf[stage],old=ms;ms*=BigInt(p);
      const next=[];
      for(const n of residues)for(let i=0;i<p;i++){
        const nn=n+old*BigInt(i);
        if(nn<=bound||nn>=ms-bound)next.push(nn);
      }
      residues=next;
      if(residues.length>500000)throw Error('Excess branches at '+stage);
    }
    const wanted=new Set(known.map(n=>(n%ms+ms)%ms));
    max=Math.max(max,residues.length);
    const before=residues.length,used=[];
    for(const condition of stages[stage]) {
      if(same(residues,wanted))break;
      const ord=BigInt(condition.order);
      if(ms%ord)throw Error('Period does not divide current modulus');
      work+=residues.length;
      const old=residues.length;
      residues=residues.filter(n=>condition.good(Number(n%ord)));
      if(residues.length!==old)used.push(condition.p);
    }
    if(used.length)audit.push({stage,before,remaining:residues.length,primes:used});
    if(ms>2n*bound && same(residues,wanted)){
      return {h:model.h,T:model.T,indexBound:String(bound),indexModulus:String(ms),lastStage:stage,maxBranches:max,work,indices:known.map(Number),audit};
    }
  }
  throw Error('Incomplete '+model.h+':'+model.T+', residues '+residues.length);
}

function runCatalog(catalog) {
  const table = primeTools(20000);
  const rows = catalog.models.map(row => {
    const result = proveModel(finiteModel(row), table, 120);
    const {audit, ...outcome} = result;
    return {...outcome, effectivePrimeTests: audit.reduce((n, step) => n + step.primes.length, 0)};
  });
  const heightCounts = {};
  for (const row of rows) heightCounts[row.h] = (heightCounts[row.h] ?? 0) + 1;
  return {
    models: rows.length,
    heightCounts,
    signedResidueTests: rows.reduce((n, row) => n + row.work, 0),
    maximumBranches: Math.max(...rows.map(row => row.maxBranches)),
    maximumStage: Math.max(...rows.map(row => row.lastStage)),
    maximumIndexBound: rows.reduce((best, row) => BigInt(row.indexBound) > BigInt(best) ? row.indexBound : best, '0'),
    rows
  };
}

const catalog = JSON.parse(readFileSync(new URL('../resonant-square-height.json', import.meta.url), 'utf8'));
console.log(JSON.stringify(runCatalog(catalog), null, 2));
