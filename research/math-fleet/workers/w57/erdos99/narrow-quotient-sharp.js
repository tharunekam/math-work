// Exact integer rank and adjacency test for the family in NARROW-QUOTIENT-SHARP.md.
// No geometric realization is asserted.
function family(b) {
  if (b===2) return {arcs:[[0,1],[1,0]],order:[0]};
  const c=b%2?1:2, m=(b-c)/2;
  const arcs=[[0,b-1],[b-1,0]];
  for(let i=1;i<m;i++) arcs.push([b-1-i,i]);
  for(let i=m;i<m+c;i++) arcs.push([0,i]);
  const order=[];
  for(let t=0;t<m;t++){
    order.push(m+c-1+t);
    if(t===0&&c===2) order.push(m);
    order.push(m-1-t);
  }
  return {arcs,order};
}
function strong(b,arcs) {
  const a=Array.from({length:b},()=>[]), r=Array.from({length:b},()=>[]);
  for(const [i,j] of arcs){a[i].push(j);r[j].push(i);}
  for(const g of [a,r]){
    const seen=new Set([0]),q=[0];
    for(let k=0;k<q.length;k++) for(const j of g[q[k]]) if(!seen.has(j)){seen.add(j);q.push(j);}
    if(seen.size!==b)return false;
  }
  return true;
}
function check(maxB) {
  let cases=0,vertices=0;
  for(let b=2;b<=maxB;b++){
    const {arcs,order}=family(b);
    if(arcs.length!==(b===2?2:Math.ceil((b-1)/2)+2))throw Error("count "+b);
    if(new Set(order).size!==b-1||order.some(i=>i<0||i>=b-1))throw Error("order "+b);
    for(const [i,j] of arcs)for(const [k,l] of arcs)if(i<k&&j<l)throw Error("antitone "+b);
    // Twice integer rank: exact even event rays, all intervening odd ranks, and both extreme intervals.
    for(let t=-1;t<=2*(b-2)+1;t++){
      const active=arcs.slice();
      order.forEach((j,k)=>{if(2*k<t)active.push([j,j+1]);else if(2*k>t)active.push([j+1,j]);});
      if(!strong(b,active))throw Error("reachability "+b+" "+t);
      cases++;
    }
    vertices++;
  }
  return {maxB,vertices,cases,arithmetic:"integer ranks, exact adjacency reachability",result:"pass"};
}
console.log(JSON.stringify(check(256),null,2));
