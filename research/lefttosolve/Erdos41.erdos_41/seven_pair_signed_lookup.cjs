'use strict';

function conflictMask(ledger,M,x,y){
  if(!Number.isSafeInteger(M)||!Number.isSafeInteger(x)||!Number.isSafeInteger(y)||
     M<0||!(M<x&&x<y))throw Error('expected 0<=M<x<y');
  function hit(p,q,a,b) {
    const index=q*M+a-b;
    return index>=0&&(ledger[3*p+q]&(1n<<BigInt(index)))!==0n;
  }
  return Number(hit(3,1,x+y,0)) | Number(hit(2,2,y,x))<<1 |
    Number(hit(2,1,2*x,y))<<2 | Number(hit(2,0,3*x,y))<<3 |
    Number(hit(2,1,2*y,x))<<4 | Number(hit(1,1,2*y,2*x))<<5 |
    Number(hit(1,0,3*x,2*y))<<6;
}

function audited(rootLimit,candidateLimit,engine) {
  if(!Number.isSafeInteger(rootLimit)||!Number.isSafeInteger(candidateLimit)||
     rootLimit<0||candidateLimit<rootLimit)throw Error('invalid finite ranges');
  function b3(row) {
    const seen=new Set();
    for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++) {
      const v=row[i]+row[j]+row[k];if(seen.has(v))return false;seen.add(v);
    }
    return true;
  }
  let roots=0,pairs=0,bad=0,boundaryTruncations=0;
  const sole=Array(7).fill(0);
  function walk(row) {
    roots++;
    const M=row.at(-1),ledger=engine.signedState(row),legal=[];
    for(let x=M+1;x<=candidateLimit;x++)if(b3([...row,x]))legal.push(x);
    for(let i=0;i<legal.length;i++)for(let j=i+1;j<legal.length;j++) {
      const x=legal[i],y=legal[j],bits=conflictMask(ledger,M,x,y);
      pairs++;
      if((bits!==0)===b3([...row,x,y]))throw Error(JSON.stringify({row,x,y,bits}));
      if(bits)bad++;
      if(bits&&(bits&(bits-1))===0)sole[31-Math.clz32(bits)]++;
      if(M+2*x<y||3*x<y||3*x<2*y)boundaryTruncations++;
    }
    for(let x=M+1;x<=rootLimit;x++)if(b3([...row,x]))walk([...row,x]);
  }
  for(let x=0;x<=rootLimit;x++)walk([x]);
  return {rootLimit,candidateLimit,nonemptyPrefixes:roots,individuallyLegalPairs:pairs,
    simultaneousCollisions:bad,uniqueTriggers:sole,negativeMaskQueries:boundaryTruncations};
}
if(typeof require!=='undefined'&&require.main===module) {
  const [a,b]=process.argv.slice(2);
  console.log(JSON.stringify(audited(Number(a??15),Number(b??35),
    require('./moving_signed_deadline_search.js')),null,2));
}
if(typeof module!=='undefined')module.exports={conflictMask,audited};
