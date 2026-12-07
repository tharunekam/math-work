import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const read = file => readFileSync(new URL(file,import.meta.url), 'utf8');
const specimens = JSON.parse(read('all-principal-independent.json'));
const pow=(a,n,p)=>{
  let b=1;
  for(a=(a%p+p)%p;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;
  return b;
};
function auditRanks(field, primes, ranks) {
  for(const [key, pairs] of Object.entries(ranks)){
    const ell=Number(key), dimension=ell===2?3:2;
    const witnesses=pairs.map(([p,r])=>{
      assert.equal((p-1)%ell,0);
      const row=primes.find(([q])=>q===p)[1].find(([q])=>q===r);
      assert(row);
      return [p,dimension===3?[-1,row[1],row[2]]:[row[1],row[2]]];
    });
    for(let i=1;i<ell**dimension;i++){
      const e=Array.from({length:dimension},(_,j)=>Math.floor(i/(ell**j))%ell);
      assert(witnesses.some(([p,units])=>{
        const v=units.reduce((z,x,j)=>z*pow(x,e[j],p)%p,1);
        return pow(v,(p-1)/ell,p)!==1;
      }));
    }
  }
}
function validate(field,primes) {
 for(const [p,rows]of primes){
    assert(Number.isSafeInteger(p)&&p>=3);
    for(let k=2;k*k<=p;k++)assert.notEqual(p%k,0);
    const coeffs=field.F.map(x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p)));
    const l=Number(BigInt(field.L)%BigInt(p));
    assert.notEqual(l,0);
    const inv=pow(l,p-2,p);
    for(const [r,u,v,a]of rows){
       const x=r*inv%p;
       assert.equal(coeffs.reduce((z,n)=>(z*x+n)%p,0),0);
       for(const w of [u,v,a])assert(Number.isInteger(w)&&w>0&&w<p);
    }
 }
}
function directRules(field,primes,ruleLabels,signs) {
 const mod=(x,p)=>(x%p+p)%p;
 const power=(x,n,p)=>{let y=1;for(x=mod(x,p);n;n=Math.floor(n/2),x=x*x%p)if(n%2)y=y*x%p;return y;};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const tables=[];
 for(const [p,labels] of [...new Set(ruleLabels.map(x=>x[0]))].map(p=>[p,ruleLabels.filter(x=>x[0]===p)])) {
   const roots=primes.find(x=>x[0]===p)[1], F=field.F.map(x=>mod(Number(BigInt(x)%BigInt(p)),p)),h=mod(Number(BigInt(field.h)%BigInt(p)),p),L=mod(Number(BigInt(field.L)%BigInt(p)),p);
   const inv=roots.map(x=>power(x[3],p-2,p));
   const rows=[];
   for(let t=0;t<p;t++){
     const bt=F[1]*t%p,t2=t*t%p,c=F[2]*t2%p,d=F[3]*(t2*t%p)%p,e=F[4]*(t2*t2%p)%p;
     for(let s=0;s<p;s++){
       let z=F[0];z=(z*s+bt)%p;z=(z*s+c)%p;z=(z*s+d)%p;z=(z*s+e)%p;
       if(z!==h)continue;
       rows.push(roots.map(([r],i)=>mod((L*s-r*t)*inv[i],p)));
     }
   }
   for(const [pp,m]of labels){
     const ex=(p-1)/m;
     if(!Number.isInteger(ex))throw Error('bad modulus');
     const pw=Array.from({length:p},(_,i)=>power(i,ex,p));
     const sig=vs=>vs.map(x=>pw[x]).join(',');
     const allowed=new Set(rows.map(sig)),candidate=[];
     const U=roots.map(r=>Array.from({length:m},(_,i)=>power(r[1],i,p))),V=roots.map(r=>Array.from({length:m},(_,i)=>power(r[2],i,p)));
     for(let i=0;i<m;i++)for(let j=0;j<m;j++){
       if(signs&&m%2===0&&signs[2]*signs[0]**(i%2)*signs[1]**(j%2)!==signs[3])continue;
       if(allowed.has(sig(roots.map((_,k)=>U[k][i]*V[k][j]%p))))candidate.push(i*m+j);
     }
     tables.push({p,m,points:rows.length,images:allowed.size,candidate});
   }
 }
 return tables;
}
function contradiction(tables) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const proj=(x,m,d)=>Math.floor(x/m)%d*d+x%m%d;
 const vars=tables.map(x=>({...x,candidate:x.candidate.slice()}));const steps=[];
 for(const a of vars)if(!a.candidate.length)return {empty:[a.p,a.m],steps};
 let changed=true;while(changed){changed=false;
   for(const b of vars)for(const a of vars){if(a===b)continue;const d=gcd(a.m,b.m),valid=new Set(b.candidate.map(x=>proj(x,b.m,d))),n=a.candidate.length;if(valid.size===d*d)continue;
   a.candidate=a.candidate.filter(x=>valid.has(proj(x,a.m,d)));if(a.candidate.length<n){changed=true;steps.push([b.p,b.m,a.p,a.m,n,a.candidate.length]);if(!a.candidate.length)return {empty:[a.p,a.m],steps};}}
 }return null;
}
const result = {};
for(const [id,rec] of Object.entries(specimens)){
  const path = id==='251_3_4' ? '../../verification/complete-unit-network/plus251-final/extended-12000.log'
                            : '../../verification/complete-unit-ideal-screen/residues/case_'+id+'.log';
  const lines=read(path).trim().split('\n');
  assert(lines.at(-1).startsWith('["finished",'));
  const header=lines.find(s=>s.startsWith('["field",')).match(/^\["field",\s*\[([\d, -]+)\],\s*(-?\d+),\s*(-?\d+),/);
  const field={F:header[1].split(',').map(x=>x.trim()),h:header[2],L:header[3]};
  const signs=JSON.parse(lines.find(s=>s.startsWith('["signs",'))).slice(1);
  const wanted=new Set([...rec.rules.map(r=>r.p),...Object.values(rec.kummer).flat().map(([p])=>p)]);
  const primes=lines.filter(s=>s.startsWith('["prime",')).map(s=>JSON.parse(s).slice(1)).filter(([p])=>wanted.has(p));
  assert.equal(wanted.size,primes.length);
  validate(field,primes);
  auditRanks(field,primes,rec.kummer);
  const tables=directRules(field,primes,rec.rules.map(z=>[z.p,z.m]),signs);
  for(const t of tables){
    const expected=rec.rules.find(r=>r.p===t.p&&r.m===t.m);
    assert.deepEqual([t.points,t.images,t.candidate.length],[expected.points,expected.images,expected.allowed]);
  }
  const cert=contradiction(tables);
  assert(cert);
  result[id]={empty:cert.empty,rules:tables.length};
}
console.log(JSON.stringify(result,null,2));
