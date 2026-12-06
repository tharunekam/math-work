'use strict';
function audit(){
  const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
  function F(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g];}
  const add=([a,b],[c,d])=>F(a*d+b*c,b*d),mul=([a,b],[c,d])=>F(a*c,b*d),sub=([a,b],[c,d])=>F(a*d-b*c,b*d),div=([a,b],[c,d])=>F(a*d,b*c);
  const num=([a,b])=>Number(a)/Number(b),fmt=x=>x.join('/');
  const one=F(1), alpha=F(30,43), kappa=F(40,59);
  function integrate(pieces){
    let Z=F(0), V=F(0);
    pieces.forEach(([l,r,w])=>{V=add(V,mul(w,sub(r,l)));Z=add(Z,mul(F(1,2),mul(w,sub(mul(r,r),mul(l,l)))));});
    const G=sub(mul(F(2),Z),V), value=div(G,sub(one,Z));
    let t=one,c=F(0);
    for(let i=0;i<20;i++){c=add(c,mul(G,t));t=mul(t,Z);}
    if(fmt(add(c,mul(t,value)))!==fmt(value))throw Error('sum of accepted gains');
    return {mass:fmt(V),firstMoment:fmt(Z),entropy:fmt(value),decimal:num(value)};
  }
  const base=[[alpha,one,one]];
  const published=integrate([[kappa,alpha,F(9,100)],...base]);
  const original=integrate(base);
  if(original.entropy!=='780/2749'||!(published.decimal>0.28510))throw Error('published bound');
  const listed=[4,75,134,169,209,249];
  const pieces=listed.map((value,i)=>[F(1000,1480-i),i===5?alpha:F(1000,1479-i),F(value,1000)]);
  const preprint=integrate([...pieces,...base]);
  let identities=0;
  const ps=[3,5,7,11,13,17,19,23,29];
  for (let cut=1;cut<=5;cut++)for(let left=cut;left<8;left++)for(let right=left+1;right<9;right++){
    const w=mask=>ps.reduce((a,p,i)=>a*BigInt(mask&(1<<i)?1:p-1),1n);
    const den=BigInt((ps[left]-1)*(ps[right]-1));
    const high=((1<<9)-(1<<cut)), chosen=(1<<left)|(1<<right);
    for(let interval=0;interval<5;interval++){
      let direct=0n,insert=0n;
      const score=mask=>ps.reduce((a,p,i)=>a+(mask&(1<<i)?p%11:0),0);
      for(let mask=0;mask<1<<9;mask++){
        if((mask&high)===chosen && score(mask)%5===interval)direct+=w(mask);
        if(!(mask&high) && score(mask|chosen)%5===interval)insert+=w(mask);
      }
      if(direct*den!==insert)throw Error('exact reinsertion with common void');
      identities++;
    }
  }
  return {original,published,usingLiTheorem2:preprint,finiteVoidReinsertionIdentities:identities,entirePrizeVerdict:null};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
