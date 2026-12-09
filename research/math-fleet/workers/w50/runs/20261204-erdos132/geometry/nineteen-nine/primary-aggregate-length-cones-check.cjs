'use strict';
const fixtures=require('./diameter-trapezoid-products-check.cjs');
const {aggregateLengthCones}=require('./primary-aggregate-length-cones.cjs');
const {separationWitness}=require('./primary-endpoint-minimum-gap.cjs');
const {upperStep}=require('./primary-five-cover-shell.cjs');
function run(){
 let checked=0;
 const result=fixtures.run((n,K,edges,domains,label)=>{
  const primary=n===12&&K===9;
  const check=aggregateLengthCones(n,K,primary?upperStep(edges):0,primary&&Boolean(separationWitness(n,edges)));
  const verdict=check(domains);if(!verdict.ok)throw Error(label+' rejected by '+verdict.rule);
  checked++;
 });
 return {...result,aggregateFixtures:checked};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
