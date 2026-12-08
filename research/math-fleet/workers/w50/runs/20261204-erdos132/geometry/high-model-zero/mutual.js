'use strict';
function modelZeroMutual(atom,z,K,F,boxes){
 const r=boxes(atom.f.split(',').map(BigInt),F,104),{c,add,sub,mul,div,sqrt,neg,overlap}=r,zero=c(0),one=c(1);
 const cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],cc=a=>[a[0],neg(a[1])];
 function sq(x){const t=mul(x,x);if(t[0]<0n)t[0]=0n;return t;}
 function clique(adj,limit){let best=0;function rec(k,p){if(best>=limit)return;best=Math.max(best,k);for(let i=0;i<p.length&&k+p.length-i>best;i++)rec(k+1,p.slice(i+1).filter(j=>adj[p[i]][j]));}rec(0,adj.map((_,i)=>i));return best;}
 return z.out.map(row=>{
  const x=r.boxes[row.root],co=div(x,c(2)),si=sqrt(sub(one,sq(co))),u=[co,si],pow=[[one,zero],u];for(let j=2;j<=3;j++)pow.push(cm(pow.at(-1),u));
  const E=sub(c(2),x);let max=0;const pending=[];
  for(const o of row.pending){
   const s=[BigInt(o.lo),BigInt(o.hi)],s2=sq(s),den=add(one,s2),v=[div(sub(one,s2),den),div(add(s,s),den)];if(o.sgn<0){v[0]=neg(v[0]);v[1]=neg(v[1]);}
   const ds=K.H.map(([a,b])=>{const w=a<0?cc(pow[-a]):pow[a],q=b?cm(w,v):w;return sub(c(2),add(q[0],q[0]));});
   const pts=o.triples.filter(([i,j,k])=>i!==j||j!==k).map(([i,j,k])=>[div(sub(add(ds[i],ds[k]),add(ds[j],ds[j])),add(E,E)),div(sub(ds[i],ds[k]),mul(c(4),si))]);
   if(o.triples.some(([i,j,k])=>i===j&&j===k))pts.push([zero,zero]);
   const adj=pts.map((p,i)=>pts.map((q,j)=>{if(i===j)return false;const d=add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1])));return ds.some(h=>overlap(d,h));}));
   const n=clique(adj,11);max=Math.max(max,n);if(n>=11)pending.push(o);
  }
  return {root:row.root,nodes:row.nodes,primaryBound:row.maxClosed,terminalBoxes:row.pending.length,mutualBound:max,pending};
 });
}
module.exports={modelZeroMutual};
