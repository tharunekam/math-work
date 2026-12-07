function check(q) {
  const K=Array.from({length:q},(_,i)=>i);
  const points=[...K.flatMap(x=>K.map(y=>[x,y,1])),...K.map(t=>[1,t,0]),[0,1,0]];
  const lines=points;
  const dot=(x,y)=>x.reduce((v,t,j)=>v+t*y[j],0)%q;
  const rows=lines.map(l=>points.flatMap((p,j)=>dot(l,p)===0?[j]:[]));
  const D=points.length, s=lines.length, m=2*(q+1), freq=Array(D).fill(0);
  let orderedIntersections=0;
  for(let i=0;i<s;i++){
    if(rows[i].length!==q+1)throw Error("line cardinality");
    for(const z of rows[i])freq[z]++;
    const on=new Set(rows[i]);
    for(let j=0;j<i;j++){
      if(rows[j].reduce((n,z)=>n+Number(on.has(z)),0)!==1)throw Error("nonunique intersection");
      orderedIntersections+=2;
    }
  }
  if(freq.some(x=>x!==q+1))throw Error("point degree");
  const a=s*(q+1),moment=freq.reduce((z,c)=>z+c*c,0);
  if(moment!==a+orderedIntersections||a*a!==D*moment||s*m*m!==D*(2*m+4*(s-1)))throw Error("equality");
  return {prime:q,palettes:s,labels:D,lineSize:q+1,orderedMixedIntersections:orderedIntersections,bothSides:s*m*m};
}
const primes=[2,3,5,7,11,13,17,19,23,29,31];
const result=primes.map(check);
console.log(JSON.stringify(result,null,2));
