'use strict';
// Cover the second rotation by two signed rational semicircles with s in [-1,1].
// Every rejection is from an outward interval disjoint from zero.
function modelZeroIntervals(atom,K,A,F,boxes,depth=20){
 const roots=boxes(atom.f.split(',').map(BigInt),F,104),{S,c,add,sub,mul,div,sqrt,neg}=roots,zero=c(0),one=c(1);
 const plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],times=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],real=n=>[c(n),zero],ok=z=>z.every(iv=>iv[0]<=0n&&iv[1]>=0n),cz=real(0);
 const fac=A.collisionFactors(K.H).horizontal,compress=z=>A.saturate(K.rect(z),fac);
 const templates=atom.triples.map(([i,j,k])=>{const z=K.build(i,j,k);return {i,j,k,p:[ [compress(z.r)], ...z.tests.map(a=>a.map(compress))]};});
 function count(p){return p.filter(q=>q.i!==q.j||q.j!==q.k).length+Number(p.some(q=>q.i===q.j&&q.j===q.k));}
 const out=[];
 for(const [root,x] of roots.boxes.entries()){
  if(x[1]<=-2n*S||x[0]>=2n*S)continue;
  if(x[0]<=-2n*S||x[1]>=2n*S)throw Error('ambiguous base unit arc');
  const co=div(x,c(2)),u=[co,sqrt(sub(one,mul(co,co)))],uc=[real(1)];
  function atU(p){while(uc.length<p.length)uc.push(times(uc.at(-1),u));return p.reduce((a,n,i)=>n?plus(a,[mul(c(n),uc[i][0]),mul(c(n),uc[i][1])]):a,cz);}
  const ts=templates.map(t=>({...t,p:t.p.map(group=>group.map(q=>q.map(atU)))}));
  function test(p,v){let z=cz;for(let j=p.length-1;j>=0;j--)z=plus(times(z,v),p[j]);return ok(z);}
  let nodes=0,maxClosed=0;const pending=[];
  function walk(lo,hi,sgn,candidates,d){nodes++;const s=[lo,hi],sq=mul(s,s),den=add(one,[sq[0]<0n?0n:sq[0],sq[1]]),v=[div(sub(one,sq),den),div(add(s,s),den)];if(sgn<0){v[0]=neg(v[0]);v[1]=neg(v[1]);}
   const live=candidates.filter(t=>t.p.every(group=>group.some(q=>test(q,v)))),n=count(live);
   if(n<=10){maxClosed=Math.max(maxClosed,n);return;}
   if(d===depth){pending.push({sgn,lo:String(lo),hi:String(hi),upper:n,triples:live.map(t=>[t.i,t.j,t.k])});return;}
   const mid=(lo+hi)>>1n;walk(lo,mid,sgn,live,d+1);walk(mid,hi,sgn,live,d+1);
  }
  for(const sgn of [-1,1])walk(-S,S,sgn,ts,0);
  out.push({root,nodes,maxClosed,pending});
 }
 return {f:atom.f,out};
}
module.exports={modelZeroIntervals};
