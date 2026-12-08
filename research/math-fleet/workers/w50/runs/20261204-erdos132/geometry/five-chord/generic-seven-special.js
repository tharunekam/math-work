'use strict';
const P=require('./projection.js'),A=require('./one-old-axial.js'),E=require('./one-old-special.js'),Seven=require('./seven-known.js'),Two=require('./two-old-axial.js');
const {data,sub,mul,scale,gcd,quo,key,C}=P;
function residual(r){
 const D=data(4),den=r.den,vals=r.vals,bag=new Set();
 const ban=[den,...E.lowOrder(4),...vals];
 for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++)ban.push(sub(vals[i],vals[j]));
 function keep(f){const p=A.drop(f,ban);if(p.length>1)bag.add(key(A.squarefree(p)))}
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
  const others=[0,1,2,3,4,5].filter(q=>q!==i&&q!==j&&q!==k);
  for(const a of vals)for(const b of vals)for(const h of vals){
   const c=Seven.cramer(D.p,i,j,k,[a,b,h],den),R=Seven.radial(c),onCircle=sub(c.B,scale(c.M,2));
   if(!onCircle.length||(!c.X.length&&!c.Y.length))continue;
   const Y=Seven.predicted(D.p,c),known=others.map(o=>vals.map(v=>sub(mul(Y[o],den),mul(v,c.M))));
   let base=A.drop(R,[...ban,c.M,onCircle]);if(base.length===1)continue;
   // At least one of the remaining three spokes is known. The other two may
   // both be unknown only if they have the same value.
   for(let a=0;a<3;a++){
    const b=(a+1)%3,h=(a+2)%3;
    let F=A.restrict(base,known[a]);if(F.length===1)continue;
    F=A.restrict(F,[...known[b],...known[h],sub(Y[others[b]],Y[others[h]])]);
    if(F.length>1)keep(F);
    // If F is universal, the radial and label relations hold already over
    // Q(t), so this location is one of the checked generic candidates.
   }
  }
 }
 return E.atoms([...bag].map(p=>({p}))).map(key);
}
module.exports={residual};
