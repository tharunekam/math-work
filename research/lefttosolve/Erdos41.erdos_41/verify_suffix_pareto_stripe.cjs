'use strict';

// Independently check an unbounded Pareto certificate using only positive
// one-, two- and three-sum masks and the certified orthants themselves.
function verifySuffixStripe(row,basis,stripe,stripes) {
  if(!Number.isSafeInteger(stripe)||!Number.isSafeInteger(stripes)||stripes<1||stripe<0||stripe>=stripes)throw Error("invalid root partition");
  let rootIndex=0;
  if(!row.length || !basis.length)throw Error('missing prefix or frontier');
  const k=basis[0].length;
  if(!k||basis.some(a=>a.length!==k))throw Error('inconsistent face dimensions');
  const strict=xs=>xs.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&(!i||xs[i-1]<x));
  function tripleCounts(xs) {
    if(!strict(xs))throw Error('sites must increase strictly');
    const s=new Set();
    for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++)for(let l=j;l<xs.length;l++){
      const z=xs[i]+xs[j]+xs[l];
      if(!Number.isSafeInteger(z)||s.has(z))throw Error('direct triple sum audit failed');
      s.add(z);
    }
    return s.size;
  }
  const direct=basis.map(v=>tripleCounts([...row,...v]));
  const le=(u,v)=>u.every((a,i)=>a<=v[i]);
  for(let i=0;i<basis.length;i++)for(let j=0;j<basis.length;j++)
    if(i!==j&&le(basis[i],basis[j]))throw Error('redundant orthant');
  const visits=Array(k+1).fill(0),expanded=Array(k).fill(0);
  function push(mask,x) {
    const d=BigInt(x),a=mask[0]|(1n<<d),b=mask[1]|(a<<d);
    return [a,b,mask[2]|(b<<d)];
  }
  let init=[0n,0n,0n];for(const x of row)init=push(init,x);
  let sites=row.slice(),suffix=[];
  function dfs(mask,faces) {
    const j=suffix.length;visits[j]++;
    if(!faces.length)throw Error('a legal prefix lies below every certificate face: '+suffix);
    if(j===k)return;
    // With j coordinates selected, a face p covers all branches whose next
    // value is at least p[k-1]-(k-1-j) because p is strictly increasing.
    const M=sites[sites.length-1], cutoff=Math.min(...faces.map(p=>p[k-1]-(k-1-j)));
    if(cutoff<=M+1)return;
    let two=0n,once=0n;
    for(const a of sites)two|=mask[2]>>BigInt(a);
    for(const a of sites)once|=two>>BigInt(a);
    let remaining=(~once)&((1n<<BigInt(cutoff))-1n)&~((1n<<BigInt(M+1))-1n);
    while(remaining){
      const b=remaining&-remaining;remaining-=b;
      const hex=b.toString(16),idx={1:0,2:1,4:2,8:3}[hex[0]];
      const x=4*(hex.length-1)+idx;
      if(two&(1n<<BigInt(2*x)))continue;
      if(j===0 && rootIndex++%stripes!==stripe)continue;
      expanded[j]++;sites.push(x);suffix.push(x);
      dfs(push(mask,x),faces.filter(p=>p[j]<=x));
      suffix.pop();sites.pop();
    }
  }
  dfs(init,basis);
  return {length:k,faces:basis.length,concreteRowsChecked:direct.length,distinctTriplesPerRow:direct[0],stripe,stripes,eligibleFirstSites:rootIndex,visits,expanded};
}
if(typeof module!=='undefined')module.exports={verifySuffixStripe};
