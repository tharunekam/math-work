'use strict';
const {signedState, candidates, addValue} = require('./moving_signed_deadline_search.js');

function inspect(seed, p, q, target) {
  if (!Array.isArray(seed) || !seed.length || !Number.isSafeInteger(target) ||
      target <= seed.length || ![p,q].every(x=>Number.isSafeInteger(x)&&x>0) ||
      !Number.isSafeInteger(p*target**3) || seed.some((x,i)=>
      !Number.isSafeInteger(x) || x<0 || (i>0 && x<=seed[i-1]) || q*x>p*(i+1)**3)) {
    throw Error('invalid prefix or threshold');
  }
  const old = new Set();
  for (let i=0;i<seed.length;i++) for (let j=0;j<=i;j++) for (let k=0;k<=j;k++) {
    const s=seed[i]+seed[j]+seed[k];
    if (old.has(s)) throw Error('prefix is not B3');
    old.add(s);
  }
  const row=seed.slice(),rows=[];
  let nodes=0;
  function visit(ledger) {
    nodes++;
    const rank=row.length+1, origin=row.at(-1);
    candidates(ledger,origin+1,Math.floor(p*rank**3/q),x=>{
      row.push(x);
      const updated=addValue(ledger,x,origin);
      if(rank===target) {
        let next=x+1;
        while ((updated[11]>>BigInt(2*x+next))&1n ||
               (updated[10]>>BigInt(x+2*next))&1n) next++;
        rows.push({row:row.slice(),next});
      } else visit(updated);
      row.pop();
    });
  }
  visit(signedState(row));
  return {nodes,rows};
}
if (require.main===module) {
  const [p,q,target,seed]=process.argv.slice(2);
  console.log(JSON.stringify(inspect(seed.split(',').map(Number),+p,+q,+target)));
}
module.exports={inspect};
