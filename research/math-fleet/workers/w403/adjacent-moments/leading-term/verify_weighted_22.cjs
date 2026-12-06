'use strict';

const {sortedKeys}=require('./separate_odd_factorials.cjs');
const {weightedSeparation,possiblePairs}=require('./weighted_order_separation.cjs');
const {replayLargePair,exactFactorialHeads}=require('./large_order_prefix.cjs');

function calculate(baseExponent=22,budgets=[160,1750,3600],headBits=4000) {
  const last=13333335, keys=sortedKeys(last);
  const weights=weightedSeparation(last,keys,baseExponent);
  const neighbors=possiblePairs(weights,keys);
  const active=neighbors.filter(row=>row.exponents.length);
  if(headBits<Math.max(...budgets)+150) throw Error('Insufficient factorial precision');
  const heads=exactFactorialHeads(active.flatMap(row=>[row.p,row.q]),headBits);
  const gridUnit=1n<<BigInt(headBits-61);
  const closed=[];
  for(const {p,q,kp,kq,exponents} of active) {
    for(const [order,key] of [[p,kp],[q,kq]]){
      const [lower,upper]=heads[order].map(BigInt);
      if(BigInt(key)*gridUnit>lower || upper>(BigInt(key)+2n)*gridUnit)
        throw Error('Inconsistent factorial enclosures');
    }
    for(const R of exponents) for(const [ordinary,exceptionalOrder] of [[p,q],[q,p]]){
      if(ordinary%3===1||exceptionalOrder<5) continue;
      let completed=false;
      for(const H of budgets){
        const tree=replayLargePair(ordinary,exceptionalOrder,R,heads,H);
        if(tree.remaining) continue;
        closed.push({ordinary,exceptional:exceptionalOrder-2,minimum_exponent:R,
          budget:H,nodes:tree.nodes,peak:tree.maxWidth,last_exponent:tree.stages.at(-1)[0]});
        completed=true;
        break;
      }
      if(!completed) throw Error('Unresolved '+[ordinary,exceptionalOrder-2,R].join('/'));
    }
  }
  return {weights,factorial_neighbors:neighbors,head_bits:headBits,budgets,closed};
}
module.exports={calculate};
if(require.main===module){
  const result=calculate();
  require('node:assert/strict').deepEqual(result,require('./weighted-separation-22.json'));
  if(process.argv.includes('--second-precision')){
    const second=calculate(22,[350,2400,4200],4700);
    const summarize=rows=>rows.map(({budget,...out})=>out);
    require('node:assert/strict').deepEqual(summarize(second.closed),summarize(result.closed));
  }
  console.log('Verified '+result.closed.length+' orientations and all factorial neighborhoods.');
}
