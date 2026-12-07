"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
function rebuild(){
  const lib=Function(read("prior-directed.js").split('const { readFileSync }')[0]+"\nreturn {masks,layer,directedLayer,forkDecision};")();
  const feasible=(n,edges)=>lib.forkDecision(n,edges,n*(n-1)*(n-2)/6-edges.length).exists;
  const four=[lib.masks(4,3).slice(1)];
  const five=[6,7].flatMap(E=>lib.layer(4,four,E).children);
  const six=[12,13,14].flatMap(E=>lib.layer(5,five,E).children);
  const seven=[21,22,23].flatMap(E=>lib.layer(6,six,E).children);
  const six0=six.filter(e=>feasible(6,e)),seven0=seven.filter(e=>feasible(7,e));
  const e11=lib.layer(5,five,11).children.filter(e=>feasible(6,e));
  const e19=lib.directedLayer(6,e11.concat(six0),19,0);
  const e20=lib.directedLayer(6,six0,20,0);
  const e31=lib.directedLayer(7,e20.children.concat(seven0),31,0);
  const e30=lib.directedLayer(7,e19.children.concat(e20.children,seven0),30,0);
  assert.deepEqual(e30.children,JSON.parse(read("eight30.json")));
  assert.deepEqual(e31.children,JSON.parse(read("eight31.json")));
  const result={
    six11:e11.length,
    seven19:{parents:e11.length+six0.length,assignments:e19.assignments,choices:e19.choices,labelled:e19.labelled,types:e19.children.length},
    seven20:e20.children.length,
    eight30:{parents:e19.children.length+e20.children.length+seven0.length,assignments:e30.assignments,choices:e30.choices,labelled:e30.labelled,types:e30.children.length},
    eight31:{parents:e20.children.length+seven0.length,assignments:e31.assignments,choices:e31.choices,labelled:e31.labelled,types:e31.children.length}
  };
  assert.deepEqual(result,JSON.parse(read("low-input-receipt.json")));
  console.log(JSON.stringify(result,null,2));
}
if(require.main===module)rebuild();
module.exports={rebuild};
