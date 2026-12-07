'use strict';

/* Count allowable assignments of named increment types in decreasing order.
   At type j the positions occupied by every higher type are already fixed. */
function verify(n) {
  if (!Number.isInteger(n) || n < 2 || n > 8) throw Error("expected order 2 through 8");
  const m = n - 1;
  const coeffs = [];
  function countVectors(rest, prefix) {
    if (prefix.length === m-1) {
      coeffs.push([...prefix,rest]);
      return;
    }
    for (let k = 0; k <= rest; k++) countVectors(rest-k,[...prefix,k]);
  }
  countVectors(n,[]);
  function permute(items, prefix, emit) {
    if (!items.length) return emit(prefix);
    for (let i = 0; i < items.length; i++) {
      permute(items.slice(0,i).concat(items.slice(i+1)), [...prefix,items[i]], emit);
    }
  }
  const patterns = new Map();
  permute(Array.from({length:n}, (_,i)=>i), [], sigma => {
    const count = Array(m).fill(0);
    for (let i = 0; i < n; i++) {
      const distance = Math.abs(sigma[i]-i);
      if (!distance) return;
      count[distance-1]++;
    }
    const id = count.join(',');
    patterns.set(id,(patterns.get(id)||0)+1);
  });
  const terms = Array.from(patterns, ([id,frequency])=>[id.split(',').map(Number),frequency]);
  const choose = (a,b) => {
    if (a<b) return 0;
    let v=1;
    for (let i=1;i<=b;i++) v=v*(a-i+1)/i;
    return v;
  };
  const choices = Array.from({length:n+1},(_,a)=>Array.from({length:n+1},(_,b)=>choose(a,b)));
  const lookup = new Map();
  function contribution(bandCount) {
    const id = bandCount.join(',');
    if (lookup.has(id)) return lookup.get(id);
    const row = coeffs.map(increments => {
      let vacant=0, assignments=1;
      for (let j=m-1;j>=0;j--) {
        vacant+=bandCount[j];
        if (vacant<increments[j]) return 0;
        assignments*=choices[vacant][increments[j]];
        vacant-=increments[j];
      }
      return assignments;
    });
    lookup.set(id,row);
    return row;
  }
  function polynomial(f) {
    const poly=new Float64Array(coeffs.length);
    for (const [distCounts,frequency] of terms) {
      const labeled=Array(m);
      for(let i=0;i<m;i++) labeled[f[i]]=distCounts[i];
      const row=contribution(labeled);
      for(let i=0;i<poly.length;i++) poly[i]+=row[i]*frequency;
    }
    return poly;
  }
  const id=Array.from({length:m},(_,i)=>i);
  const natural=polynomial(id);
  let orders=0,equal=0,strict=0;
  permute(id,[],f=>{
    const p=polynomial(f);
    let larger=false;
    for(let j=0;j<p.length;j++) {
      if(p[j]<natural[j])throw Error('negative increment coefficient');
      if(p[j]>natural[j])larger=true;
    }
    orders++;
    if(larger)strict++;else equal++;
  });
  return {n,monomials:coeffs.length,orders,equal,strict};
}
if (require.main === module) {
  const orders = process.argv[2] ? [Number(process.argv[2])] : [2,3,4,5,6,7];
  console.log(JSON.stringify(orders.map(verify), null, 2));
}
module.exports={verify};
