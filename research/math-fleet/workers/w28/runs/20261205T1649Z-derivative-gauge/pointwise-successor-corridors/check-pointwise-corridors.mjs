// Node >=18. Run: node check-pointwise-corridors.mjs
// Integer ceiling bounds enumerate complete prime-wheel residues; no floating point
// enters the finite arithmetic checks. The final decimal strings are display only.
const SCALE = 1000000n;
const gcd = (a,b) => b ? gcd(b,a%b) : a;
function certify(u,v,wheel) {
  const [num,den] = u;
  const W=wheel.reduce((a,b)=>a*b,1);
  const residues=Array.from({length:W},(_,r)=>gcd(r,W)===1);
  const kmax=Math.floor((v*den-num)/den);
  const head=Math.min(W-1,kmax);
  const ups=Array.from({length:head+1},(_,t)=>{
    const n=BigInt(num+t*den), d=BigInt(den);
    return (SCALE*d+n-1n)/n;
  });
  let best=0n, extremal=0;
  for(let r=0;r<W;r++) {
    if(!residues[r]) continue;
    let val=0n;
    for(let t=0;t<=head;t++) if(residues[(r+t)%W]) val+=ups[t];
    if(val>best) {best=val;extremal=r;}
  }
  // Block l occupies lW,...,(l+1)W-1; at most phi(W) residues survive.
  const phi=residues.filter(Boolean).length;
  let tail=0n;
  for(let l=1;l*W<=kmax;l++) {
    const d=BigInt(l*W);
    tail+=(SCALE*BigInt(phi)+d-1n)/d;
  }
  return {u:num+'/'+den,v,W,head_ceiling:String(best),head_residue:extremal,
          tail_ceiling:String(tail),upper_in_millionths:String(best+tail)};
}
const cases=[
  [[1,1],63,[2,3,5,7,11,13],2],
  [[3,4],11,[2,3,5],2],
  [[1,3],31,[2,3,5,7,11],4],
  [[1,2],1000,[2,3,5,7,11],4],
  [[1,1],524288,[2,3,5,7,11],4],
  [[1,4],524288,[2,3,5,7,11],8]
].map(([u,v,w,B])=>{
 const out=certify(u,v,w);
 if(BigInt(out.upper_in_millionths)>=BigInt(B)*SCALE) throw Error('threshold');
 return {...out,threshold:B};
});
function finiteEulerCheck() {
 const N=6000, phi=Array.from({length:N+1},(_,i)=>i);
 const large=Array(N+1).fill(0),sq=Array(N+1).fill(true);
 for(let p=2;p<=N;p++) {
   if(large[p]) continue;
   for(let m=p;m<=N;m+=p){large[m]=p;phi[m]-=phi[m]/p;}
   for(let m=p*p;m<=N;m+=p*p)sq[m]=false;
 }
 let edges=0, shrinking=0, largeDefect=0;
 for(const [a,b] of [[3,10],[17,47],[31,58],[71,97]]) {
   for(let m=2;m<=N;m++) {
     if(!sq[m])continue;
     const p=large[m],A=m/p;
     const h=b*phi[A]-a*A, k=b*phi[m]-a*m;
     if(h<=0||k<=0)continue;
     if(k!==p*h-b*phi[A] || large[A]>=p)throw Error('exact Euler identity');
     // T_child=p*T_parent/delta, for T_parent=b*A/h, delta=k/h.
     if(BigInt(m)*BigInt(h)!==BigInt(a)*BigInt(A)**2n+BigInt(A)*BigInt(h+k))throw Error('quadratic height recurrence');
     edges++;
     if(k<h)shrinking++;
     if(k>b*2)largeDefect++;
   }
 }
 return {edges,shrinking,defect_above_two:largeDefect};
}
console.log(JSON.stringify({scale:String(SCALE),cases,finite_euler:finiteEulerCheck()},null,2));
