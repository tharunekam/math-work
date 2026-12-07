import assert from 'node:assert/strict';
import fs from 'node:fs';

const prior = JSON.parse(fs.readFileSync(new URL('./profile-certificates.json', import.meta.url)));
const exact = JSON.parse(fs.readFileSync(new URL('./integer-axis-sections.json', import.meta.url)));
function rankOverPrime(rows,labels,p=101){
 const basis=[],witness=[];for(let i=0;i<rows.length;i++){let v=labels.map(k=>+rows[i].includes(k));for(let j=0;j<labels.length;j++){
   if(!v[j])continue; if(basis[j]){const a=v[j];for(let t=j;t<labels.length;t++)v[t]=(v[t]-a*basis[j][t]+p*p)%p;}
   else{let inv=1;while((v[j]*inv)%p!==1)inv++;basis[j]=v.map(x=>(x*inv)%p);witness.push(i);break;}
 }}return {rank:witness.length,witness};}

assert.deepEqual(exact.map(z => z.id), prior.profiles.map(z => z.id));
for (const [i,z] of exact.entries()) {
  const p = prior.profiles[i];
  const mask = BigInt('0x' + z.id);
  const labels = Array.from({length:39}, (_,i) => i+1).filter(k => !(mask & (1n << BigInt(k-1))));
  assert.deepEqual(labels, p.labels);
  assert.equal(z.rotationMask,p.rotationMask);
  const width = labels.map((k,i) => k+((z.rotationMask>>i)&1));
  const height = labels.map((k,i) => 2*k+1-width[i]);
  for (const dimensions of [width,height]) assert.equal(dimensions.filter(q => q%4===2).length%2,0);
  for (const [name,tangent,normal] of [['horizontal',width,height],['vertical',height,width]]) {
    const record = z[name];
    const counts = labels.map(() => 0);
    assert.equal(record.sections.length,134);
    for (const row of record.sections) {
      assert.equal(row.length,new Set(row).size);
      const ix = row.map(k => labels.indexOf(k));
      assert(ix.every(i => i>=0));
      assert.equal(ix.reduce((sum,i) => sum+tangent[i],0),134);
      for (const i of ix) counts[i]++;
    }
    assert.deepEqual(counts, normal);
    const chosen = record.witness.map(i => record.sections[i]);
    assert.equal(chosen.length,25);
    assert.equal(rankOverPrime(chosen,labels).rank,25);
  }
}
console.log('All six fixed rotations support 134 whole sections on both axes. All twelve section incidence matrices have rank 25 modulo 101.');
