'use strict';
const {coverAtMost}=require('./diameter-blocks.cjs');
const providers={connected:()=>require('./primary-five-cover-shell.cjs'),vector:()=>require('./primary-five-cover-shell.cjs'),five:()=>require('./primary-five-cover-shell.cjs'),matching:()=>require('./primary-five-cover-shell.cjs'),midpoint:()=>require('./primary-five-cover-shell.cjs'),fast:()=>require('./primary-fast-shell.cjs'),hall:()=>require('./primary-hall-shell.cjs'),long:()=>require('./primary-long-color-shell.cjs'),turn:()=>require('./primary-triangle-turn-shell.cjs'),gap:()=>require('./primary-gap-shell.cjs'),mixed:()=>require('./primary-mixed-rank-shell.cjs')};
/* This is the primary diameter of the full 19-site set. The local twelve-pin
   graph must have minimum vertex cover at least four by the 16/8 theorem. */
function initialize(mode='fast'){const provider=providers[mode];if(!provider)throw Error('unknown geometric propagation mode');
 const solver=provider().engine(12,11,true,false,true,true,false,true,['matching','midpoint','vector','connected'].includes(mode),['midpoint','vector','connected'].includes(mode),mode==='vector',mode==='connected'),ids=solver.graphs.map((e,i)=>coverAtMost(e,(['five','matching','midpoint','vector','connected'].includes(mode))?4:3)?-1:i).filter(i=>i>=0);
 if(solver.graphs.length!==786||ids.length!==((['five','matching','midpoint','vector','connected'].includes(mode))?340:671))throw Error('twelve-endpoint orbit census mismatch');
 return {ids,one:(i,budget)=>solver.one(i,budget)};}
module.exports={initialize};
if(require.main===module){const fs=require('node:fs'),[shard='0',shards='1',budget='180000',output,mode='fast',skip='0',take='99999']=process.argv.slice(2);
 const part=Number(shard),parts=Number(shards),g=initialize(mode),ids=g.ids.filter((_,j)=>j%parts===part).slice(+skip,+skip+ +take),result={part,parts,budget:+budget,mode,ids,rows:[]};
 if(!Number.isInteger(part)||!Number.isInteger(parts)||part<0||part>=parts||!(+budget>=1))throw Error('invalid shell partition');
 for(const i of ids){result.rows.push(g.one(i,+budget));if(output)fs.writeFileSync(output,JSON.stringify(result));}
 if(!output)console.log(JSON.stringify(result));
}
