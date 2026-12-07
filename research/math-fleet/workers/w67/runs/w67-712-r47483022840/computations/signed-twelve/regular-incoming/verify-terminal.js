"use strict";
const assert=require("node:assert/strict");
const {placementsRegular,balancedRegular,options129}=require("./degrees.js");
const {makeQuickRegular}=require("./row-sieve.js");
const {solveRegular}=require("./incoming-search.js");
const results=require("./terminal-receipt.json");
const kOpt=process.argv[2];
for(const expected of results){
 const k=expected.k;if(kOpt!==undefined&&k!==Number(kOpt))continue;
 let index=0,kept=0,terminal=[];
 for(const p of placementsRegular(k)){
   const quick=makeQuickRegular(p.counts);
   balancedRegular(p,options129,sig=>{
     const i=index++;
     if(!quick(sig))return;
     kept++;
     if(!solveRegular(sig,false).possible)return;
     const v=solveRegular(sig,true);
     assert.equal(v.possible,false);
     terminal.push([i,v.nodes,v.rounds,v.maskTests,v.cliqueCuts]);
   });
 }
 assert.equal(kept,expected.total);assert.deepEqual(terminal,expected.terminal);
 console.log(JSON.stringify({k,signatures:index,rowViable:kept,branched:terminal.length,
   nodes:terminal.reduce((n,row)=>n+row[1],0),survivors:0}));
}
