"use strict";
const {placementsRegular,balancedRegular,options129}=require("./degrees.js");
const {makeQuickRegular}=require("./row-sieve.js");
const expected=require("./receipt.json");
const assert=require("node:assert/strict");
for(const want of expected.rowSieve){
 let total=0,kept=0;
 for(const p of placementsRegular(want.k)){
   const valid=makeQuickRegular(p.counts);
   balancedRegular(p,options129,s=>{total++;if(valid(s))kept++;});
 }
 assert.equal(total,want.total);assert.equal(kept,want.kept);
 console.log(JSON.stringify({isolates:want.k,total,kept}));
}
