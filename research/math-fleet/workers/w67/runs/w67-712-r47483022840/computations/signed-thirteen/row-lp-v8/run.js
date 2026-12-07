const build=require("./model.js");
const solve=require("./phase-one.js");
const createSimplex=require("./simplex.js");
const index=Number(process.argv[2]||7208);
const cases={7208:[3,3,0,0,4,4,4,8,8,9,16,16,18],7210:[3,3,0,1,4,4,4,8,8,8,16,16,18]};
if(!cases[index])throw Error("Choose case7208 or7210");
const model=build({index,signatures:cases[index],special_count:2});
const result=solve(model,"return ("+createSimplex.toString()+")();",{budget_ms:60000});
console.log(JSON.stringify(result,null,2));
