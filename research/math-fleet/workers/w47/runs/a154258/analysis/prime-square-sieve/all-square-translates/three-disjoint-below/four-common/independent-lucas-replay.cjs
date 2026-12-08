function audit(rows,covered,summary){
 const known=new Set();
 function trial(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true}
 function pow(a,e,n){let r=1n;const b=BigInt(a),m=BigInt(n);for(const digit of e.toString(2)){r=r*r%m;if(digit==='1')r=r*b%m}return r}
 for(const [P,g,qs] of rows){
  if(!Number.isSafeInteger(P)||P<2||known.has(P))throw Error('bad prime node');
  if(g===0){if(P>10000||qs.length||!trial(P))throw Error('failed trial leaf')}
  else if(!(g>1&&g<P&&qs.every(q=>known.has(q))&&qs.reduce((n,q)=>n*BigInt(q),1n)===BigInt(P)-1n&&
    pow(g,P-1,P)===1n&&[...new Set(qs)].every(q=>pow(g,(P-1)/q,P)!==1n)))throw Error('failed Lucas order');
  known.add(P)
 }
 const selected=covered.filter(([m])=>m>=summary.lo&&m<=summary.hi);
 if(known.size!==summary.positive_lucas_nodes||selected.length!==summary.shared||!selected.every(([m,d])=>known.has(m*m-d)))throw Error('unbound shared witness');
 for(const ex of summary.isolated)for(const [h,p] of ex.examples)if(!known.has(p)||![2,3,11,27].includes(h))throw Error('unbound original-set witness');
 return known
}
module.exports={audit};
