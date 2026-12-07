const build=require("./model.js");
const solve=require("./phase-one-async.js");
const createSimplex=require("./simplex.js");
const entry={index:7210,signatures:[3,3,0,1,4,4,4,8,8,8,16,16,18],special_count:2,hole_count:5};
(async()=>{
  const model=build(entry);
  const result=await solve(model,"return ("+createSimplex.toString()+")();",{budget_ms:45000,maxPivots:20000,max_rounds:3,on_budget:async result=>console.error(JSON.stringify(result))});
  console.log(JSON.stringify(result,null,2));
})().catch(error=>{console.error(error);process.exitCode=1;});
