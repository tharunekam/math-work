'use strict';
// Exact in the real cubic subfield of Q(zeta_7), or in Q for a hexagon.
// Barycentric rows are kept integral by using the first triple determinant.
function certifyLowChordLifts(order,gap,M,R,probes) {
  const deg=order===6?1:3;
  const C=x=>Array.from({length:deg},(_,i)=>i?0n:BigInt(x)),u=deg===1?C(1):[0n,1n,0n];
  const add=(a,b)=>a.map((z,i)=>z+b[i]),sub=(a,b)=>a.map((z,i)=>z-b[i]);
  function mul(a,b) {
    const w=Array(2*deg-1).fill(0n);for(let i=0;i<deg;i++)for(let j=0;j<deg;j++)w[i+j]+=a[i]*b[j];
    for(let i=w.length-1;i>=3;i--){w[i-3]+=w[i];w[i-2]+=2n*w[i];w[i-1]-=w[i];}return w.slice(0,deg);
  }
  const zero=a=>a.every(z=>z===0n),red=a=>Number((a.reduceRight((v,c)=>v*BigInt(M.u)+c,0n)%BigInt(M.prime)+BigInt(M.prime))%BigInt(M.prime));
  if(deg===3&&M.mod(M.u**3+M.u**2-2*M.u-1)!==0)throw Error('wrong cubic reduction');
  const k=sub(C(4),mul(u,u)),X=[C(2),u],Y=[C(0),C(1)];
  for(let i=2;i<order;i++){X.push(sub(mul(u,X[i-1]),X[i-2]));Y.push(sub(mul(u,Y[i-1]),Y[i-2]));}
  const pins=X.map((x,i)=>[x,Y[i]]).filter((_,i)=>i!==0&&(order===6||i!==gap));
  const labels=[1,2,3].map(j=>[sub(C(8),mul(C(4),X[j])),C(0),C(0),C(0)]).concat(pins.map(([x,y])=>[C(4),mul(C(-2),x),mul(C(-2),mul(k,y)),C(1)]));
  const minus=(p,q)=>p.map((x,i)=>sub(x,q[i])),det=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
  const e=minus(pins[1],pins[0]),f=minus(pins[2],pins[0]),D=det(e,f);
  if(!red(D))throw Error('singular transferred frame');
  const rows=pins.slice(3).map(p=>{const v=minus(p,pins[0]),b=det(v,f),c=det(e,v);return [sub(add(b,c),D),sub(C(0),b),sub(C(0),c),D];});
  const collisions=labels.concat(labels.flatMap((v,i)=>labels.slice(0,i).map(w=>minus(v,w))));
  function proportional(a,b){const j=b.findIndex(z=>!zero(z));return j>=0&&a.every((v,i)=>zero(sub(mul(v,b[j]),mul(a[j],b[i]))));}
  const bad=new Set(probes.filter(q=>!q.probe).map(q=>q.line)), touched=new Set();
  let coordinateTests=0,collisionRows=0;
  for(let h=0;h<2;h++)for(let n=0;n<4096;n++) {
    const w=[n>>9,(n>>6)&7,(n>>3)&7,n&7],A=[0,1,2,3].map(j=>rows[h].reduce((s,c,i)=>add(s,mul(c,labels[w[i]][j])),C(0)));
    const a=A.map(red),tag=M.key(a);if(tag!==M.key(M.form(M.rows[h],w)))throw Error('barycentric mismatch');
    for(let j=0;j<4;j++){coordinateTests++;if((a[j]===0)!==zero(A[j]))throw Error('coefficient collapsed');}
    if(bad.has(tag)){if(!collisions.some(b=>proportional(A,b)))throw Error('ungrounded collision '+tag);touched.add(tag);collisionRows++;}
  }
  if(touched.size!==bad.size)throw Error('unused discarded planes');
  const constantWords=R.univ.filter(w=>{const a=w&7;return w===a*4681;}).length;
  if(constantWords!==8)throw Error('constant words missing');
  return {coordinateTests,collisionRows,collisionPlanes:touched.size,freeBound:5+1+R.univ.length-constantWords};
}
module.exports={certifyLowChordLifts};