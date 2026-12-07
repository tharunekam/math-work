const assert=require("node:assert/strict");
const primaryLow=require("./A-skeletons.js");
const filter=require("./A-filter.js");
const mark=require("./A-marked.js");
const canonical=require("./canonical-marked.js");
const coverage=require("./compare-low.js");
const prepare=require("./prepare-high.js");
const finish=require("./finish-primary.js");
const rebuild=require("./independent-seven.js");
const mitm=require("./independent-mitm.js");
const expected=require("./summary.json");
const input=mark(filter(primaryLow()));
assert.deepEqual(input,require("./marked.json"));
const independent=require("./independent-low.js");
const lowRecords=[];
for(const config of independent.lowTypes()){
  const result=independent.enumerateLow(config);
  for(const item of result.orbits)lowRecords.push({isoT:config.isoT,isoQ:config.isoQ,rows:item.rows,types:item.types});
}
assert.deepEqual(lowRecords,require("./independent-low-roster.json"));
assert.deepEqual(coverage(input,lowRecords,filter,mark,canonical),expected.independent_low_coverage);
const first={nodes:0,complete_cross:0,high_pairs_compatible:0,high_orientations:0,witnesses:0};
const second={firstTriples:0,secondTriples:0,matchingMarginals:0,compatible:0};
for(const group of input){
 const generated=prepare([group]);
 assert.equal(generated.instances.length,group.marked.length);
 for(const instance of generated.instances){const result=finish(instance);assert.equal(result.witness,null);for(const key of Object.keys(first))first[key]+=result.stats[key];}
 for(let s=0;s<group.marked.length;s+=20){
  for(const instance of rebuild([{...group,marked:group.marked.slice(s,s+20)}])){const result=mitm(instance);for(const key of Object.keys(second))second[key]+=result[key];}
 }
}
assert.deepEqual(first,expected.primary);assert.deepEqual(second,expected.independent);
console.log(JSON.stringify({primary:first,independent:second,all_checks_pass:true},null,2));
