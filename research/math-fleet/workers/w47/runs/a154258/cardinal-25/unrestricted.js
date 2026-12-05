'use strict';
const {generate,search}=require('./finite-cover.js');
const [parity,budget,three,five]=process.argv.slice(2).map(Number);
if(![0,1].includes(parity)||!Number.isInteger(budget)||budget<1||budget>40||
   !Number.isInteger(three)||three< -1||three>2||!Number.isInteger(five)||five< -1||five>4) {
    throw Error('Usage: node unrestricted.js PARITY BUDGET THREE FIVE');
}
const data=generate(1000000000000000,parity,4);
// Every odd prime lies in the fourth band. The three size quotas are vacuous.
// The complete collider set is used and there is no least-period restriction.
const r=search(data,budget,[0,0,0],[[3,three],[5,five]],'deep');
console.log(JSON.stringify({parity,budget,three,five,shifts:data.n,explicitPrimes:data.classes.length,...r}));
