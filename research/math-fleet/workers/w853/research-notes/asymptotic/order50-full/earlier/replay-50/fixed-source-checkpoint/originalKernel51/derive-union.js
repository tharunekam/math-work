"use strict";
function derive(inputs,runtime,low,high,pr){
 const R=runtime({sources:inputs.sources,data:{}});
 const domain=R.get('affine-quota'), n=inputs.natural.n, pairs=pr.map((j,i)=>[i+1,j]);
 const D=R.get('exact-domain').exactDomain(n,high,pairs,domain.domain,low);
 if(!D)throw Error('empty interval-prefix domain');
 const groups=R.get('transposition-panels').groups(n),log=R.get('tangent').logBounds;
 const a=R.get('fixed-law52').anchor52(inputs,runtime,D.center,groups);
 const tested=domain.compare(a,D,log);
 return {pr,lower:tested.lower,strict:tested.strict,forms:D.forms};
}
module.exports={derive};
if(require.main===module){
 const fs=require('node:fs'),{runtime}=require('./cell-runtime'),input=require('./prefix-inputs.json'),prefixes=require('./interval-candidates.json');
 const [i,candidate]=process.argv.slice(2),row=derive(input,runtime,56,64,prefixes[Number(i)]);
 if(candidate)require('node:assert/strict').deepEqual(row,JSON.parse(fs.readFileSync(candidate)));
 else console.log(JSON.stringify(row));
}
