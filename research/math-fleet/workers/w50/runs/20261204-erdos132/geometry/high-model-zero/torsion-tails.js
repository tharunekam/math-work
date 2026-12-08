'use strict';
// For base orders six and seven every v=u^k places all six pins in that polygon.
// Such a host cannot have eight old chords. Remove these roots in the exact cyclotomic field.
function torsionTails(records,K,A,F,boxes){
 function calc(row){
  const n=row.f==='-1,1'?6:row.f==='-1,-2,1,1'?7:0;if(!n)throw Error('unexpected unresolved rotation');
  const phi=F.phi(n),d=phi.length-1;
  function reduce(p){p=p.slice();for(let i=p.length-1;i>=d;i--){const t=p[i];for(let j=0;j<d;j++)p[i-d+j]-=t*phi[j];}p.length=Math.min(p.length,d);while(p.length&&!p.at(-1))p.pop();return p;}
  const pow=[[1n]];for(let j=1;j<n;j++)pow.push(reduce(F.shift(pow.at(-1),1)));
  // Check that the lift from the real trace really has precisely this order.
  const tr=F.add(pow[1],pow.at(-1)),f=row.f.split(',').map(BigInt);let check=[];for(let i=f.length-1;i>=0;i--)check=reduce(F.add(reduce(F.mul(check,tr)),[f[i]]));if(check.length||2*(f.length-1)!==d)throw Error('cyclotomic trace mismatch');
  function clean(p){let a=K.rect(p).map(reduce);const trim=()=>{while(a.length&&!a.at(-1).length)a.pop();};trim();
   for(const t of pow)while(a.length>1){const q=Array(a.length-1);q[q.length-1]=a.at(-1);for(let j=q.length-2;j>=0;j--)q[j]=F.add(a[j+1],reduce(F.mul(t,q[j+1])));if(F.add(a[0],reduce(F.mul(t,q[0]))).length)break;a=q;trim();}
   return a;
  }
  const r=boxes(f,F,104),{c,add,sub,mul,div,neg,sqrt}=r,one=c(1),zero=c(0),cz=[zero,zero];
  const plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],times=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],squares=a=>{const q=mul(a,a);if(q[0]<0n)q[0]=0n;return q;},at=(p,z)=>{let v=cz;for(let i=p.length-1;i>=0;i--)v=plus(times(v,z),p[i]);return v;},possible=z=>z.every(t=>t[0]<=0n&&t[1]>=0n);
  const grade=[];for(const rr of row.fibers){const co=div(r.boxes[rr.root],c(2)),u=[co,sqrt(sub(one,squares(co)))];for(const q of rr.pending){
   const s=[BigInt(q.lo),BigInt(q.hi)],ss=squares(s),den=add(one,ss),v=[div(sub(one,ss),den),div(add(s,s),den)];if(q.sgn<0){v[0]=neg(v[0]);v[1]=neg(v[1]);}
   function works(p){return possible(at(clean(p).map(w=>at(w.map(c0=>[c(c0),zero]),u)),v));}
   const keep=q.triples.filter(([i,j,k])=>{const z=K.build(i,j,k);return works(z.r)&&z.tests.every(t=>t.some(works));});
   const upper=keep.filter(([i,j,k])=>i!==j||j!==k).length+Number(keep.some(([i,j,k])=>i===j&&j===k));
   grade.push({root:rr.root,sgn:q.sgn,lo:q.lo,hi:q.hi,upper});
  }}return {i:row.i,order:n,grade};
 }
 return records.filter(z=>z.fibers.some(r=>r.pending.length)).map(calc);
}
module.exports={torsionTails};
