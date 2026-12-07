"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
function rebuild(){
  const original=read("prior-directed.js");
  const lib=Function(original.split('const { readFileSync }')[0]+"\nreturn {masks,layer,forkDecision,directedLayer,signature,isomorphic,code};")();
  const feasible=(n,e,h)=>lib.forkDecision(n,e,n*(n-1)*(n-2)/6-e.length-h).exists;
  const four=[lib.masks(4,3).slice(1)];
  const five=[6,7].flatMap(e=>lib.layer(4,four,e).children);
  const six=[12,13,14].flatMap(e=>lib.layer(5,five,e).children);
  const seven=[21,22,23].flatMap(e=>lib.layer(6,six,e).children);
  const seven0=seven.filter(e=>feasible(7,e,0)),seven1=seven.filter(e=>e.length>=22&&feasible(7,e,1));
  const e20=lib.directedLayer(6,six.filter(e=>feasible(6,e,0)),20,0).children;
  const e32=lib.directedLayer(7,e20.concat(seven0),32,0).children;
  const e33=lib.directedLayer(7,seven0,33,0).children;
  const e34=lib.layer(7,seven0.filter(e=>e.length>=22),34).children.filter(e=>feasible(8,e,0));
  const e34one=lib.layer(7,seven1,34).children.filter(e=>feasible(8,e,1));
  const e35one=lib.layer(7,seven1,35).children.filter(e=>feasible(8,e,1));
  const eight=e32.concat(e34,e33);
  assert.deepEqual(eight,JSON.parse(read("eight-parents.json")));
  const fifty=lib.directedLayer(8,e34one.concat(e35one),50,1).children;
  assert.deepEqual(fifty,JSON.parse(read("E50-H1.json")));
  const fortyEight=lib.directedLayer(8,e32.concat(e33,e34),48,0).children;
  assert.deepEqual(fortyEight.map(e=>lib.code(9,e)),JSON.parse(read("E48-H0.json")).map(e=>lib.code(9,e)));
  const buckets=new Map(),unique=[];
  const result={parents:eight.length,directions:0,choices:0,labelled:0,withinParentTypes:0,unique:0,comparisons:0};
  for(const parent of eight){
    const growth=lib.directedLayer(8,[parent],47,0);
    result.directions+=growth.assignments;result.choices+=growth.choices;result.labelled+=growth.labelled;result.withinParentTypes+=growth.children.length;
    for(const edges of growth.children){
      const key=lib.signature(9,edges);
      if(!buckets.has(key))buckets.set(key,[]);
      const group=buckets.get(key);
      if(!group.some(other=>{result.comparisons++;return lib.isomorphic(9,edges,other);})){group.push(edges);unique.push(edges);}
    }
  }
  result.unique=unique.length;
  assert.deepEqual(unique,JSON.parse(read("E47-H0.json")));
  assert.deepEqual(result,JSON.parse(read("roster-receipt.json")));
  return result;
}
if(require.main===module)console.log(JSON.stringify(rebuild(),null,2));
module.exports={rebuild};
