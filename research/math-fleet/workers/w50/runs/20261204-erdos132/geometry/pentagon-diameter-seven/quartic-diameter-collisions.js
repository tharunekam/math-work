'use strict';
const C=x=>[x,0,0,0],z=[0,1,0,0],sum=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
function mul(a,b){
  const r=Array(7).fill(0);
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)r[i+j]+=a[i]*b[j];
  for(let i=6;i>=4;i--)for(let k=1;k<=4;k++)r[i-k]-=r[i];
  return r.slice(0,4);
}
const power=n=>Array.from({length:n}).reduce(x=>mul(x,z),C(1));
const conj=a=>a.reduce((v,c,i)=>sum(v,mul(C(c),power((5-i)%5))),C(0));
const eq=(a,b)=>a.every((x,i)=>x===b[i]), norm=x=>mul(x,conj(x));
function certificate(){
  const L=norm(sub(C(1),power(2))),sqrt5=sum(C(1),mul(C(2),sum(z,power(4))));
  if(!eq(mul(sqrt5,sqrt5),C(5)))throw Error('quadratic identity');
  const proofs=[];
  for(const F of [[5,-10,10,-5,1],[5,5,0,0,1]]){
    const seen=new Set(),roots=[];
    for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(a!==b){
      const t=sub(power(a),power(b));
      const val=F.slice().reverse().reduce((x,c)=>sum(mul(t,x),C(c)),C(0));
      if(!eq(val,C(0)))continue;
      if(seen.has(t.join(',')))throw Error('repeated root');
      seen.add(t.join(','));
      const P=power(2),X=sum(P,t),Y=conj(X);
      let reason;
      if(!eq(norm(t),L))reason='wrong radius';
      else if(eq(X,Y))reason='sites 4 and 5 coincide';
      else if(eq(X,power(4)))reason='sites 4 and 3 coincide';
      else{
        const excess=sub(norm(sub(P,Y)),L);
        if(eq(excess,C(5)))reason='squared length 05 exceeds the diameter square by 5';
        else if(eq(excess,sub(C(5),sqrt5)))reason='squared length 05 exceeds the diameter square by 5-sqrt(5)';
        else throw Error('unclassified directed diagonal');
      }
      roots.push({a,b,reason});
    }
    if(roots.length!==4)throw Error('incomplete quartic');
    proofs.push({F,roots});
  }
  return proofs;
}
module.exports={certificate};
if(require.main===module)console.log(JSON.stringify(certificate(),null,2));
