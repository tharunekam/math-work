"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const data=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const primary=require("./regular-ten.js"),regular=require("./regular-ten-direct.js");
const one=require("./one-hole.js"),direct=require("./one-hole-direct.js");
const eight=data("eight-parents.json"),p47=data("E47-H0.json"),p48=data("E48-H0.json"),p50=data("E50-H1.json");
const r0=data("regular-primary.json"),r1=data("regular-independent.json"),r2=data("one-hole-primary.json"),r3=data("one-hole-independent.json");
assert.deepEqual(require("./sharp.js").verifyWitness(data("sharp-example.json")),{vertices:10,ordinary:66,holes:0,forks:54,arcs:38});
for(let i=0;i<eight.length;i++)assert.deepEqual(primary.runEight(eight[i],i),r0.results[i]);
for(const [E,h,parents,primaryRows,directTotal]of [[47,0,p47,r2.from47,r3.totals[0]],[48,0,p48,r2.from48,r3.totals[1]],[50,1,p50,r2.from50,r3.totals[2]]]){
  const totals={E,parents:parents.length,orientations:0,allIncomingOutgoing:0,qualified:0,rejected:0,minimumBad:1000};
  for(let i=0;i<parents.length;i++){
    const graph=parents[i],actual=one.testNine(graph,h,i);
    assert.equal(actual.children.length,0);assert.deepEqual(actual.stats,primaryRows[i]);
    const local={index:i,orientations:0,allIncomingOutgoing:0,qualified:0,rejected:0,minimumBad:1000};
    const reg={index:i,nodes:0,orientations:0,allIncomingOutgoing:0,forkCompatible:0,degreeCompatible:0,tetrahedronRejected:0};
    const rs=one.boundedRows(9,graph,h,rows=>{
      local.orientations++;
      const checked=direct.independentHoleLifts(graph,rows,1-h);
      for(const key of ["allIncomingOutgoing","qualified","rejected"])local[key]+=checked[key];
      local.minimumBad=Math.min(local.minimumBad,checked.minimumBad);
      if(E===47){
        const valid=regular.exactRegularE67(graph,rows);
        assert.equal(valid.witnesses.length,0);
        for(const [key,count]of Object.entries(valid.stats))reg[key]+=count;
      }
    });
    if(E===47){
      reg.nodes=rs.nodes;reg.orientations=rs.assignments;
      assert.deepEqual({stats:reg,witnesses:[]},r1.results[i]);
      assert.deepEqual(local,r3.from47[i]);
    }
    for(const key of ["orientations","allIncomingOutgoing","qualified","rejected"])totals[key]+=local[key];
    totals.minimumBad=Math.min(totals.minimumBad,local.minimumBad);
  }
  assert.deepEqual(totals,directTotal);
}
console.log(JSON.stringify({status:"PASS",E67:r1.total,E69:r3.totals,sharp:{E:66,H:0},signedBound:66},null,2));
