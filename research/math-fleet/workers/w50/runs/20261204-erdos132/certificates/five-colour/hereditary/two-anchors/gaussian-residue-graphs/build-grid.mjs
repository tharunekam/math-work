import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { largePrimeProfiles } from './large-prime.mjs';
import { residueProfiles } from './small-primes.mjs';
import { lean } from './emit-kernel.mjs';
const out=process.argv[2];
if(!out) throw Error('Supply an output directory');
mkdirSync(out,{recursive:true});
const primes=[5,11,13,17,19,23,29,31,37,41,43,47,53,59,61], registry=[];
for(const p of [0,...primes]){
  const rows=p?residueProfiles(p,true).map(r=>({U:r.U,points:r.S,vertices:r.count,edges:r.edges})):largePrimeProfiles();
  if (p && rows.length!==p+1) throw Error('projective slope omitted');
  if (rows.some(r=>r.edges>r.vertices)) throw Error('not a pseudoforest');
  const module='GaussianGrid'+p;
  writeFileSync(join(out,module+'.lean'),lean(p,rows));
  registry.push({module,p,rows:rows.length,vertices:rows.map(r=>r.vertices),edges:rows.map(r=>r.edges)});
}
const exceptional=residueProfiles(7);
if (!exceptional.some(row=>row.count===49&&row.edges===98)) throw Error('missing seven counterexample');
writeFileSync(join(out,'manifest.json'),JSON.stringify(registry,null,2)+'\n');
console.log(JSON.stringify(registry.map(r=>[r.p,r.rows])));
