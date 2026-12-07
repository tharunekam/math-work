'use strict';
// Mixed signed-sum ledgers. M is a constant endpoint bound for all searched rows.
const M=7000;
function addValue(old,x) {
  const plus=BigInt(x),minus=BigInt(M-x), next=Array(12);
  for(let p=0;p<=3;p++) for(let q=0;q<=2;q++) {
    const i=3*p+q;
    let bits=old[i];
    if(p>0)bits|=next[i-3]<<plus;
    if(q>0)bits|=next[i-1]<<minus;
    next[i]=bits;
  }
  return next;
}
function signedState(row){
  let state=Array(12).fill(0n);state[0]=1n;
  for(const x of row)state=addValue(state,x);
  return state;
}
function candidates(ledger,lo,hi,use) {
  if(lo>hi)return 0;
  let mask=(~(ledger[11]>>BigInt(2*M+lo)))&((1n<<BigInt(hi-lo+1))-1n);
  let base=lo,oneAllowed=0;
  while(mask!==0n) {
    let word=Number(mask&0xffffffffn)>>>0;
    while(word!==0) {
      const bit=(word & -word)>>>0;
      const x=base+31-Math.clz32(bit);
      oneAllowed++;
      if(!((ledger[10]>>BigInt(M+2*x))&1n))use(x);
      word=(word & (word-1))>>>0;
    }
    base+=32;mask>>=32n;
  }
  return oneAllowed;
}
function solve(seed,cutoff=[5543,5832],target=19) {
  if(seed.some((x,i)=>x*cutoff[1]>=cutoff[0]*(i+1)**3))
    return {seed,cutoff,price:cutoff.slice(),best:null,nodes:0,oneAllowed:0};
  const row=seed.slice();let price=cutoff.slice(),nodes=0,oneAllowed=0,best=null;
  function visit(ledger){
    nodes++;
    const rank=row.length+1,cap=Math.floor((price[0]*rank**3-1)/price[1]);
    if(cap>M)throw Error('endpoint cap');
    const count=candidates(ledger,row.at(-1)+1,cap,x=>{
      row.push(x);
      if(rank===target) {
        let p=0,q=1;
        row.forEach((a,i)=>{if(a*q>p*(i+1)**3){p=a;q=(i+1)**3;}});
        if(p*price[1]<price[0]*q){price=[p,q];best=row.slice();}
      } else visit(addValue(ledger,x));
      row.pop();
    });
    oneAllowed+=count;
  }
  visit(signedState(row));return {seed,cutoff,price,best,nodes,oneAllowed};
}

// node signed_deadline_search.js target numerator denominator prefixCsv
if(typeof module!=='undefined' && require.main===module) {
  const [target,p,q,...rest]=process.argv.slice(2);
  if(rest.length!==1)throw Error('expected target p q comma-separated-prefix');
  console.log(JSON.stringify(solve(rest[0].split(',').map(Number),[Number(p),Number(q)],Number(target))));
}

if (typeof module !== 'undefined') module.exports = {M, addValue, candidates, signedState, solve};
