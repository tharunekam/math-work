import {readFileSync} from 'node:fs';
import {factorEngine} from '../origin-catalog/origin-catalog.mjs';
import {cfField} from '../sadowski-two-branch-inputs/continued-fractions.mjs';
import {splitSelmer,selmer} from '../sadowski-universal-pell-quadratic/specializations.mjs';

function universalFibers(parameters) {
  const primes = [];
  for (let p = 5; p < 1000; p += 2) {
    let prime = true;
    for (let d = 2; d*d <= p; ++d) if (p%d === 0) prime = false;
    if (prime) primes.push([p,new Set(Array.from({length:p},(_,i)=>i*i%p))]);
  }
  const fibers = new Map();
  for (const t of parameters) {
    const v = BigInt(t), D = 8n + 10n*v - v*v, G = 5n*v*v - 2n*v - 40n;
    const F = v**4n + 76n*v*v + 64n;
    const branch = {'1':1n,v,M:v-4n,L:v+2n,I:v-6n,J:3n*v+4n,G,H:v*v-4n*v-8n,D};
    const values = [-1n,2n,3n,5n,11n,23n,67n,branch.M,branch.L,F,v,G,branch.H,branch.I,branch.J,D];
    const basis = [], witnesses = [];
    for (const [p,squares] of primes) {
      const l = BigInt(p);
      const residues = values.map(a=>Number((a%l+l)%l));
      if (residues.includes(0)) continue;
      let row = residues.reduce((acc,r,i)=>acc|(squares.has(r)?0:1<<i),0);
      for (let j=0; j<16 && row; j++) {
        if (!(row & (1<<j))) continue;
        if (basis[j]) row ^= basis[j];
        else {basis[j]=row; witnesses.push(p);break;}
      }
      if(witnesses.length===16) break;
    }
    if(witnesses.length!==16) throw Error('specialization square classes at '+v);
    fibers.set(t,{branch, D, P:6n*branch.M*branch.L*F,Q:4n*v*G*G});
  }
  return fibers;
}

function sectorHalves(id){
 const f=cfField(29),{ad,su,mu,m,sc,sqf,gd,dv}=f,D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m);
 const p=sc(mu(mu(mu(D,[-4,1].map(m)),[2,1]),F),6),q=sc(mu(mu(D,[0,1]),mu(G,G)),4);
 const A=[[0],[-56,2,1],[-24,-14,3]],X=A.map(v=>mu(mu(F,G),ad(D,v.map(m))));
 const raw=[[mu(p,q),sc(p,-1)],[p,mu(p,su(p,q))],...X.map(x=>[x,su(x,p)])];
 let fs={'1':[1],v:[0,1],M:[-4,1].map(m),L:[2,1],I:[-6,1].map(m),J:[4,3],D,G,H:[-8,-4,1].map(m)},T=id.split('*').reduce((a,k)=>mu(a,fs[k]),[1]);function offD(z){let u=sqf(z);return dv(u,gd(u,T))[0]}
 let bad=[];for(let bits=0;bits<32;bits++){let t=[[1],[1]];for(let j=0;j<5;j++)if(bits>>j&1)for(let k=0;k<2;k++)t[k]=sqf(mu(t[k],raw[j][k]));let mask=t.map(offD);if(mask.every(v=>v.length===1))bad.push(bits)}return {prime:29,classes:32,zeroModuloD:bad,legs:raw.map(a=>a.map(offD))};
}

function verifyBranchPairs(cert) {
  const rational=['1','v','M','L','I','J'];
  const ids=rational.flatMap((a,i)=>rational.slice(i+1).map(b=>a+'*'+b)).concat(['G','H']);
  if(JSON.stringify(cert.primes)!==JSON.stringify([2,3,5,11,23,67]) ||
      JSON.stringify(cert.classes.map(r=>r.branch))!==JSON.stringify(ids)) throw Error('branch list');
  const ks=[1n,-1n];
  for(const p of cert.primes)ks.push(...ks.map(k=>BigInt(p)*k));
  const places=new Set(cert.classes.flatMap(r=>r.fibers));
  const fibers=universalFibers(places), engine=factorEngine();
  const absolute=u=>u<0n?-u:u;
  let count=0, witnesses=0;
  for(const entry of cert.classes) {
    if(entry.fibers.length!==128)throw Error('missing constant');
    const parity=sectorHalves(entry.branch);
    if(String(parity.zeroModuloD)!=='0')throw Error('half over '+entry.branch);
    let localWitnesses=0;
    for(let i=0;i<ks.length;i++) {
      const f=fibers.get(entry.fibers[i]);
      const multiplier=ks[i]*f.D*entry.branch.split('*').reduce((a,key)=>a*f.branch[key],1n);
      const roots=[0n,multiplier*f.P,multiplier*f.Q].sort((a,b)=>a<b?-1:1);
      const p=roots[1]-roots[0],q=roots[2]-roots[0],scale=absolute(multiplier);
      const factored={factor(n){
        if(n%scale!==0n)throw Error('known root scale');
        const out=new Map(engine.factor(n/scale));
        for(const [prime,e] of engine.factor(scale))out.set(prime,(out.get(prime)||0)+e);
        return out;
      }};
      const first=splitSelmer(p,q,factored);
      if(first.rankUpper!==0)throw Error('first Selmer '+entry.branch+' '+ks[i]);
      const second=selmer({p:String(p),q:String(q),primes:first.support});
      if(second.rankBound!==0)throw Error('second Selmer '+entry.branch+' '+ks[i]);
      localWitnesses+=second.local.reduce((n,l)=>n+l.witnesses.length,0);
      count++;
    }
    if(localWitnesses!==entry.localWitnesses)throw Error('local witness count');
    witnesses+=localWitnesses;
  }
  if(count!==2176 || witnesses!==65510 || places.size!==30)throw Error('aggregate totals');
  return {branchPairs:ids.length,constantClasses:ks.length,specializations:count,distinctParameters:places.size,localWitnesses:witnesses};
}

const cert=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyBranchPairs(cert),null,2));
