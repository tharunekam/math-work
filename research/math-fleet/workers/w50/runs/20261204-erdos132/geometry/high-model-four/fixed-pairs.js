'use strict';
function fixedSymmetricPairs(start,stop,roots,K,F,boxes,characterRing){
 const r=boxes([0n,1n],F,104),{c,add,sub,mul,div,sqrt,neg,overlap}=r,zero=c(0),one=c(1),two=c(2);
 const sq=x=>{const p=mul(x,x);if(p[0]<0n)p[0]=0n;return p;},cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],conj=z=>[z[0],neg(z[1])],unit=x=>{const a=div(x,two);return [a,sqrt(sub(one,sq(a)))];},dist=(p,q)=>add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1])));
 function maxClique(adj){let best=0;function visit(k,p){best=Math.max(best,k);for(let i=0;i<p.length&&k+p.length-i>best;i++)visit(k+1,p.slice(i+1).filter(j=>adj[p[i]][j]));}visit(0,adj.map((_,i)=>i));return best;}
 const rows=[],off=new Map();for(let i=start;i<Math.min(stop,roots.length);i++)for(let j=i;j<roots.length;j++)for(const sign of [1,-1]){
  const a=roots[i],b=roots[j],phase=b.phase.map((z,t)=>t===1?z:sign*z),R=characterRing(a.phase,phase,F);
  if(R.collides(K.H)){rows.push({i,j,sign,collides:true});continue;}
  const u=unit(a.x),vb=unit(b.x),v=sign>0?vb:conj(vb),p=[one,zero],up=[p,u,cm(u,u)],vp=[p,v,cm(v,v)],D=K.H.map(([h,k])=>{const z=cm(h<0?conj(up[-h]):up[h],vp[k]);return sub(two,add(z[0],z[0]));});
  const pins=[conj(u),p,u,v,cm(u,v),conj(v)],denX=mul(two,sub(two,a.x)),denY=mul(c(4),u[1]);
  const vs=[];for(const [m,n,l] of a.triples){const t=[div(sub(add(D[m],D[l]),add(D[n],D[n])),denX),div(sub(D[m],D[l]),denY)];
   if(!pins.every(z=>{const h=dist(z,t);return D.some(s=>overlap(h,s));}))continue;
   if(overlap(add(sq(t[0]),sq(t[1])),one)){const id=(m*8+n)*8+l;if(!off.has(id))off.set(id,K.build(m,n,l).off);if(R.vanishes(off.get(id),K))continue;}
   vs.push(t);
  }
  const adj=vs.map((p,k)=>vs.map((q,l)=>k!==l&&D.some(s=>overlap(dist(p,q),s)))),maximum=maxClique(adj);
  rows.push({i,j,sign,tripleCandidates:vs.length,maximum});
 }return rows;
}
module.exports={fixedSymmetricPairs};
