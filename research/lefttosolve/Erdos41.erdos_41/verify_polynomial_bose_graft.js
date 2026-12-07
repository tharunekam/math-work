// Exact finite checks of the modular graft. Run with node verify_polynomial_bose_graft.js.
"use strict";
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function prime(a) { if (a<2) return false; for (let d=2;d*d<=a;d++) if (a%d===0) return false; return true; }
function divisors(a) { const out=[]; for(let d=1;d*d<=a;d++) if(a%d===0){out.push(d);if(d*d!==a)out.push(a/d);} return out; }
function fieldBlock(q) {
  const size=q**3, L=size-1;
  for(let poly=size+1;poly<2*size;poly+=2) {
    let x=1; const exp=[], log=new Int32Array(size).fill(-1);
    do { log[x]=exp.length; exp.push(x); x*=2;if(x>=size)x^=poly; } while(x!==1);
    if(exp.length!==L)continue;
    const sub=[0];for(let i=0;i<q-1;i++)sub.push(exp[i*(L/(q-1))]);
    const block=sub.map(t=>log[2^t]);if(block.some(t=>t<0))throw Error("zero in logarithm chart");
    return {block,L,poly};
  }
  throw Error("no primitive polynomial");
}
function verifyB3(row,L=0) {
  const sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const s=row[i]+row[j]+row[k], key=L?s%L:s;
    if(sums.has(key))throw Error("triple collision"); sums.add(key);
  }
  return sums.size;
}
function countsMod(row,g) { const m=new Map();for(const a of row){const r=a%g;m.set(r,(m.get(r)||0)+1);}return [...m.values()].reduce((s,v)=>s+v*v,0); }
function pairSums(row) { const s=[];for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)s.push(row[i]+row[j]);return s; }
function gaps(s) {const d=[];for(let i=0;i<s.length;i++)for(let j=0;j<i;j++)if(s[i]!==s[j])d.push(Math.abs(s[i]-s[j]));return d;}
const report=[], rows=[];
for(let j=1;j<=3;j++){
  const M=4**j, {block,L,poly}=fieldBlock(M), old=rows.flat();
  verifyB3(block,L);
  const ds=divisors(L);
  for(const g of ds) if(g*countsMod(block,g)>M*M+4*M*g)throw Error("cyclic subgroup capacity");
  const oldg=gaps(old), oldpairs=gaps(pairSums(old));
  let chosen=null,checked=0,collisions=0;
  for(let w=M*M+1;w<=2*M*M && checked<24;w++) {
    if(!prime(w)||oldg.some(x=>x%w===0))continue;
    let coprime=true, power=1n;
    for(let k=1;k<=2*j;k++){power*=64n;if(k>j&&(power-1n)%BigInt(w)===0n)coprime=false;}
    if(!coprime)continue;
    checked++;
    for(let u=1,units=0;u<L&&units<16;u++){
      if(gcd(u,L)!==1)continue;units++;
      const b=block.map(z=>(u*z)%L).sort((a,b)=>a-b);
      const forbidden=new Set(oldpairs.filter(z=>z%w===0).map(z=>z/w));
      const hit=new Set();
      for(let i=0;i<b.length;i++)for(let k=0;k<i;k++)if(forbidden.has(b[i]-b[k]))hit.add(b[i]);
      collisions+=hit.size;
      const kept=b.filter(z=>!hit.has(z));if(!chosen||kept.length>chosen.kept.length)chosen={w,u,kept};
    }
  }
  if(!chosen)throw Error("no available multiplier");
  const {w,u,kept}=chosen, V=old.length?Math.max(...old):0,T=4*(V+w*L+1);
  rows.push(kept.map(b=>T+w*b));
  const n=rows.flat().length, triples=verifyB3(rows.flat());
  if(triples!==n*(n+1)*(n+2)/6)throw Error("incomplete count");
  report.push({M,poly,w,u,candidates:checked,removed: M-kept.length,deleted_in_all_tests:collisions,sites:n,height:Math.max(...rows.flat()),triples});
}
console.log(JSON.stringify(report));
