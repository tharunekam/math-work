'use strict';
const assert=require('node:assert/strict');
const {readFileSync}=require('node:fs');
const {join}=require('node:path');
const {models}=require('./pasch-cone-fillings.cjs');
const {markedPlaneTables}=require('./seven-direction-star.cjs');
const {sixtyFive,forcedHull,addLines}=require('./pentahedron-equality-geometry.cjs');
const {census,orbits,profiles}=require('./pentahedron-exterior-supports.cjs');
const {geometryFromSupports,allLocalOptions}=require('./pentahedron-exterior-geometry.cjs');
function replaySeed(z,tables,w) {
  const n=z.n, seed=[Math.floor(w/(n*n)),Math.floor(w/n)%n,w%n];
  const op=z.op.map(row=>new Int16Array(row));
  for(const table of tables)for(const l of table.triples)for(let i=0;i<3;i++)for(let j=0;j<i;j++){
    const a=l[i],b=l[j],c=l[3-i-j];
    if(op[a][b]>=0 && op[a][b]!==c)throw Error('inconsistent table');
    op[a][b]=op[b][a]=c;
  }
  const seen=new Set(seed),points=[...seed];
  for(let j=0;j<points.length && points.length<=13;j++)for(let i=0;i<j;i++){
    const p=op[points[i]][points[j]];if(p>=0&&!seen.has(p)){points.push(p);seen.add(p);}
  }
  return points.length>13||z.planes.some(H=>points.filter(x=>H.includes(x)).length>=4&&points.some(x=>!H.includes(x)));
}
function testExceptional(row,types,certificate) {
  const z=geometryFromSupports(row.supports);
  const hosts=[4,5,6,7,8,9], tables=allLocalOptions(z,types,hosts);
  assert.ok(hosts.every(h=>tables[h].length===26));
  const remaining={};
  for(const h of [4,5,7]){
    const excluded=new Set();
    for(const [i,v,w] of certificate.prune[h]){
      assert.ok(hosts.includes(v)&&v!==h&&!excluded.has(i)&&i>=0&&i<26);
      assert.equal(w.length,26);
      for (const [j,seed] of w.entries())assert.ok(replaySeed(z,[tables[h][i],tables[v][j]],seed));
      excluded.add(i);
    }
    remaining[h]=tables[h].map((_,i)=>i).filter(i=>!excluded.has(i));
    assert.deepEqual(remaining[h],[2,3,10,11,20,21]);
  }
  const rejected=new Set();
  for(const [i,j,k,seed] of certificate.three){
    assert.ok(remaining[4].includes(i)&&remaining[5].includes(j)&&remaining[7].includes(k));
    assert.ok(replaySeed(z,[tables[4][i],tables[5][j],tables[7][k]],seed));
    rejected.add([i,j,k].join(','));
  }
  assert.equal(rejected.size,remaining[4].length*remaining[5].length*remaining[7].length);
}
function testLocalRestriction() {
  const z=sixtyFive('triangle'), planes=z.planes.map((h,i)=>i<9?h:[]), keep=new Set(planes.flat());
  const lines=z.lines.filter(l=>l.every(x=>keep.has(x)));
  assert.equal(keep.size,57);assert.equal(lines.length,36);
  const op=z.op.map((row,i)=>Int16Array.from(row,(v,j)=>keep.has(i)&&keep.has(j)&&keep.has(v)?v:-1));
  const smaller={...z,planes,lines,op};
  const traces=JSON.parse(readFileSync(join(__dirname,'pentahedron-triangle-equality-traces.json'),'utf8'));
  for(const [w,required] of traces){
    const decode=c=>[Math.floor(c/4225),Math.floor(c/65)%65,c%65];
    assert.ok([...decode(w),...required.flatMap(decode)].every(p=>keep.has(p)));
    assert.equal(forcedHull(addLines(smaller,required),decode(w)).reason,'foreign');
  }
  assert.equal(traces.length,534);
}

testLocalRestriction();
assert.equal(census(21,false).length,0);
const n22=census(22,false);
assert.equal(n22.length,90);
assert.deepEqual(orbits(n22).map(a=>a.size).sort((a,b)=>a-b),[30,60]);
assert.equal(census(22,true).length,0);
const n23=census(23,true), section=orbits(n23);
assert.equal(n23.length,20);assert.equal(section.length,1);
const types=models.map(m=>markedPlaneTables(m));
const cert=JSON.parse(readFileSync(join(__dirname,'pentahedron-68-point-exclusion.json'),'utf8'));
testExceptional(section[0],types,cert);
console.log(JSON.stringify({minimumUnion:69, exterior21:0, exterior22:n22.length,
  exterior22AfterPhysicalTest:0, exterior23:n23.length, exterior23Orbits:1,
  pairWitnesses:1560, tripleWitnesses:216},null,2));
