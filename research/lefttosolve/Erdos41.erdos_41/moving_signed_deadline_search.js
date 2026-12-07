'use strict';
// Mixed signed-sum ledgers with the current greatest selected site as reflection origin.
function addValue(old,x,origin) {
  const plus=BigInt(x),delta=BigInt(x-origin), twiceDelta=2n*delta, next=Array(12);
  for(let p=0;p<=3;p++) for(let q=0;q<=2;q++) {
    const i=3*p+q;
    let bits=q===0?old[i]:old[i]<<(q===1?delta:twiceDelta);
    if(p>0)bits|=next[i-3]<<plus;
    if(q>0)bits|=next[i-1];
    next[i]=bits;
  }
  return next;
}
function signedState(row){
  let state=Array(12).fill(0n);state[0]=1n;
  let m=0; for(const x of row){state=addValue(state,x,m);m=x;}
  return state;
}
function candidates(ledger,lo,hi,use) {
  const M=lo-1;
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
function solve(seed,cutoff,target,excludedRow) {
  const positiveInteger=x=>Number.isSafeInteger(x)&&x>0;
  if(!positiveInteger(target)||!seed.length||target<=seed.length||
      cutoff.length!==2||!cutoff.every(positiveInteger)||
      seed.some((x,i)=>!Number.isSafeInteger(x)||x<0||(i>0&&x<=seed[i-1]))) {
    throw Error('invalid target, rational cutoff, or increasing prefix');
  }
  if(excludedRow!==undefined&&(!Array.isArray(excludedRow)||excludedRow.length!==target||
      excludedRow.some((x,i)=>!Number.isSafeInteger(x)||x<0||(i>0&&x<=excludedRow[i-1])))) {
    throw Error('excluded row must be an increasing row of the target length');
  }
  const rankPower=target**3;
  const maxProduct=cutoff[0]*rankPower;
  const lastCap=Math.floor((maxProduct-1)/cutoff[1]);
  if(!Number.isSafeInteger(maxProduct)||!Number.isSafeInteger(rankPower*lastCap)) {
    throw RangeError('rational-price comparisons exceed exact integer precision');
  }
  if(seed.some((x,i)=>x>Math.floor((cutoff[0]*(i+1)**3-1)/cutoff[1]))) {
    return {seed,cutoff,price:cutoff.slice(),best:null,nodes:0,oneAllowed:0};
  }
  const sums=new Set();
  for(let i=0;i<seed.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++) {
    const value=seed[i]+seed[j]+seed[k];
    if(sums.has(value))throw Error('prefix is not B3');
    sums.add(value);
  }
  const row=seed.slice();let price=cutoff.slice(),nodes=0,oneAllowed=0,best=null;
  function visit(ledger){
    nodes++;
    const rank=row.length+1,cap=Math.floor((price[0]*rank**3-1)/price[1]);
    const origin=row.at(-1);
    const count=candidates(ledger,row.at(-1)+1,cap,x=>{
      row.push(x);
      if(rank===target) {
        let p=0,q=1;
        row.forEach((a,i)=>{if(a*q>p*(i+1)**3){p=a;q=(i+1)**3;}});
        const excluded=excludedRow!==undefined&&row.every((x,i)=>x===excludedRow[i]);
        if(!excluded&&p*price[1]<price[0]*q){price=[p,q];best=row.slice();}
      } else visit(addValue(ledger,x,origin));
      row.pop();
    });
    oneAllowed+=count;
  }
  visit(signedState(row));return {seed,cutoff,price,best,nodes,oneAllowed};
}


if(typeof module!=='undefined' && require.main===module){
  const [target,p,q,prefix,excluded]=process.argv.slice(2);
  if(!prefix)throw Error('expected target p q comma-separated-prefix');
  const row=prefix.split(',').map(Number);
  const excludedRow=excluded===undefined?undefined:excluded.split(',').map(Number);
  console.log(JSON.stringify(solve(row,[Number(p),Number(q)],Number(target),excludedRow)));
}

if (typeof module !== 'undefined') {
  module.exports = {solve, signedState, candidates, addValue};
}
