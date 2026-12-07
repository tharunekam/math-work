'use strict';
// Count every completion of a given B3 prefix when the last coordinate is already fixed.
// The fixed-origin ledgers retain signed sums for interior as well as exterior insertions.
const {M, addValue, candidates, signedState} = require('./signed_deadline_search.js');

function anchoredCount(prefix, target, numerator, denominator, terminal, first) {
  if (!prefix.length || ![target,numerator,denominator,terminal].every(Number.isSafeInteger) ||
      target < prefix.length + 2 || terminal < 0 || terminal > M ||
      (first!==null && !Number.isSafeInteger(first)) ||
      prefix.some((x,i) => !Number.isSafeInteger(x) || x < 0 || (i && x<=prefix[i-1])) ||
      !Number.isSafeInteger(target**3*numerator) || !Number.isSafeInteger(terminal*denominator) ||
      prefix.at(-1) >= terminal || numerator<=0 || denominator<=0)
    throw Error('invalid prefix, target, fixed terminal, or price');
  const cap = rank => Math.min(terminal-1, Math.floor(numerator*rank**3/denominator));
  const rows=[], nodes=Array(target+1).fill(0);
  if (terminal*denominator > numerator*target**3 || prefix.some((v,i)=>v>cap(i+1)))
    return {first, nodes, rows};
  const seed=prefix.concat(terminal), sums=new Set();
  for(let i=0;i<seed.length;i++) for(let j=0;j<=i;j++) for(let k=0;k<=j;k++) {
    const value=seed[i]+seed[j]+seed[k];
    if(sums.has(value)) return {first,nodes,rows};
    sums.add(value);
  }
  const row=prefix.slice();
  function visit(ledger) {
    nodes[row.length]++;
    const rank=row.length+1;
    const register=x=>{
      if ((ledger[9]>>BigInt(3*x))&1n) return;
      row.push(x);
      if (rank===target-1) rows.push(row.concat(terminal));
      else visit(addValue(ledger,x));
      row.pop();
    };
    const fixed=first!==null && rank===prefix.length+1;
    const lo=fixed?Math.max(first,row.at(-1)+1):row.at(-1)+1;
    const hi=fixed?Math.min(first,cap(rank)):cap(rank);
    candidates(ledger,lo,hi,register);
  }
  visit(signedState(seed));
  return {first,nodes,rows};
}
if (typeof module!=='undefined' && require.main===module) {
  const [target,p,q,terminal,prefix,first]=process.argv.slice(2);
  const result=anchoredCount(prefix.split(',').map(Number),Number(target),Number(p),Number(q),
                             Number(terminal),first===undefined?null:Number(first));
  console.log(JSON.stringify(result));
}
if (typeof module!=='undefined') module.exports={anchoredCount};
