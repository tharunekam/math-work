'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
const {markedPlaneTables}=require('./seven-direction-star.cjs');
const {census,orbits}=require('./pentahedron-exterior-supports.cjs');
const {geometryFromSupports,allLocalOptions}=require('./pentahedron-exterior-geometry.cjs');
const {tripleCatalogue}=require('./pentahedron-triangle-equality.cjs');
const {checkThreeCompanionTraces,universal,tightRelations,reduceRelations,coordinateTables,joinAB}=require('./pentahedron-tight-triples.cjs');
const {makeHullChecker,prunePairDomains,tripleTrial,squareCandidates}=require('./pentahedron-sparse-table-check.cjs');

function checkJoined(z,join,bodies) {
  const tables=join.vars.map(h=>coordinateTables(z,h,bodies));
  const check=makeHullChecker(z);
  for(const row of join.rows){
    row.forEach((v,i)=>check.setTable(tables[i][v]));
    assert.ok(check.fail());
  }
}
function checkSquare(z,U,ref,rel) {
  const {all,live}=squareCandidates(z,U,U.bodies,ref);
  assert.equal(all,64512);assert.equal(live.length,512);
  const hosts=[0,2,6,9], tables=hosts.map(h=>coordinateTables(z,h,U.bodies));
  const extra=coordinateTables(z,1,U.bodies), check=makeHullChecker(z);
  const r=rel.find(v=>v.vars.join(',')==='0,1,2');
  assert.ok(r);let tested=0;
  for(const row of live){
    row.forEach((v,i)=>check.setTable(tables[i][v]));
    for(const q of r.rows)if(q[0]===row[0]&&q[2]===row[1]){
      check.setTable(extra[q[1]]);assert.ok(check.fail());++tested;
    }
  }
  assert.equal(tested,2048);
}
function physicalTriple(z,types,pruneHosts,hosts,expect) {
  const options=allLocalOptions(z,types,pruneHosts);
  const {dom,dead}=prunePairDomains(z,options,pruneHosts);
  assert.equal(dead,false);
  assert.deepEqual(hosts.map(h=>dom[h].length),expect);
  assert.equal(tripleTrial(z,options,dom,hosts).length,0);
}
function main(){
  const types=models.map(m=>markedPlaneTables(m));
  const catalogue=tripleCatalogue(), ref=catalogue.geometry;
  checkThreeCompanionTraces(ref,catalogue.witnesses);
  const U=universal(catalogue);
  assert.equal(U.triples.length,30336);
  const c24=census(24,true),a=orbits(c24), c25=census(25,true),b=orbits(c25);
  assert.equal(c24.length,855);assert.equal(c25.length,40);
  assert.equal(a.length,11);assert.equal(b.length,2);
  for(const [i,row] of a.entries()){
    const z=geometryFromSupports(row.supports);
    if(i<9){
      const rel=tightRelations(z,U,ref);
      assert.ok(rel.length>0);
      if(i===2||i===4){
        assert.ok(reduceRelations(rel));
        if(i===2){const join=joinAB(rel[0],rel[1]);assert.equal(join.rows.length,1792);checkJoined(z,join,U.bodies);}
        else checkSquare(z,U,ref,rel);
      }else assert.equal(reduceRelations(rel),false);
    }else if(i===9)physicalTriple(z,types,[7,8,9,5,6,1,2,3],[7,8,9],[14,14,14]);
    else physicalTriple(z,types,[4,5,6,7,8,9],[4,5,7],[6,6,6]);
  }
  physicalTriple(geometryFromSupports(b[0].supports),types,[7,8,9,4,5,6],[7,8,9],[14,14,14]);
  physicalTriple(geometryFromSupports(b[1].supports),types,[9,7,8,6,5,2,3],[7,8,9],[55,55,26]);
  return {minimumUnion:71,count24:c24.length,orbits24:a.length,count25:c25.length,orbits25:b.length,
    tripleTraceCount:catalogue.witnesses.length,projectedTriples:U.triples.length,squareCandidates:64512,
    squareRemainder:512,fiveTableRows:2048,lastTripleChoices:55*55*26};
}
if(require.main===module)console.log(JSON.stringify(main(),null,2));
module.exports={main};
