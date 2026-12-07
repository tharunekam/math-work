const fs=require('node:fs'),path=require('node:path'),base=__dirname,read=f=>fs.readFileSync(path.join(base,f),'utf8');
const {encode,inspect}=require('./encode.cjs'),make=require('./control.cjs'),solve=require('./solver.cjs'),vendor=read('minisat.js');
const got=JSON.parse(read('controls.json')).map(x=>{const d=make(x),q=encode(d,{pinArcs:x.r,pinHoles:x.h}),s=solve(q,vendor,60000);if(s.status!=='SAT')throw Error(s.status);return {cnfVariables:q.variables,cnfClauses:q.clauses.length,assignment:inspect(d,s.rows,s.holes)};});
if(JSON.stringify(got)!==JSON.stringify(JSON.parse(read('control-receipt.json'))))throw Error('control mismatch');console.log(JSON.stringify(got));
