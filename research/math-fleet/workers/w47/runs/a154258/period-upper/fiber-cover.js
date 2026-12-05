"use strict";
const {universe}=require("./period-universe.js");
const {shrink}=require("./period-fibers.js");
const {matrix}=require("./bounded-cover.js");
const {solveFixed}=require("../cardinal-25/period-pools/fixed-search.js");
const D=Number(process.argv[2]), parity=Number(process.argv[3]), count=24576, seed=35117;
if (!Number.isInteger(D)||D<6||D>150||![0,1].includes(parity)) throw Error("Expected a period cutoff of 6 to 150 and a parity of 0 or 1.");
const all=universe(D),{core,layers}=shrink(all,parity);
const result=solveFixed(matrix(core,parity,count,seed),count,50000,18);
console.log(JSON.stringify({period_upper:D,parity,prime_periods:all.map(r=>[r.p,r.t]),
  layers,core:core.map(r=>r.p),samples:count,seed,search:result},null,2));
