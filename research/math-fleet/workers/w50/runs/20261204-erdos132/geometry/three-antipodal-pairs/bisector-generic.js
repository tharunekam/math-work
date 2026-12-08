'use strict';
const P=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js'),E=require('../five-chord/one-old-special.js'),Copr=require('../five-chord/coprime-filter.js'),H=require('./bisector-system.js'),G=require('./antipodal-grade.js');
const {T,sub,add,mul,sq,scale,key,gcd}=P;
function grade(row){
 const [a,b,c]=row.z,d=row.d,M=scale(d,2),den=sq(d),D=sub(scale(den,4),sq(a));
 const coeff=[sub(scale(mul(b,d),2),mul(a,c)),sub(scale(mul(c,d),2),mul(a,b))];
 const old=H.old.map(z=>H.affine(z,row.z,d)),s=H.spoke.map(z=>H.affine(z,row.z,d)),v=[...old,s[row.missing]],rows=[];
 const bad=[T,d,sub(mul(sq(T),add(scale(d,2),a)),d),...old,...s];
 for(let i=0;i<old.length;i++)for(let j=0;j<i;j++)bad.push(sub(old[i],old[j]));
 for(let i=0;i<s.length;i++)for(let j=0;j<i;j++)bad.push(sub(s[i],s[j]));
 const col=old.map(x=>Copr.drop(sub(x,v[7]),bad)).filter(f=>f.length>1);
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
   const B=add(v[i],v[j]),X=sub(v[j],v[i]),Y=sub(B,scale(v[k],2));
   const F=sub(mul(D,mul(sub(B,M),M)),sub(mul(den,add(sq(X),sq(Y))),mul(mul(a,d),mul(X,Y))));
   let f=Copr.drop(F,[...bad,...col]);if(f.length===1)continue;
   const Z=add(mul(coeff[0],X),mul(coeff[1],Y));
   for(const eq of [L=>sub(add(B,Y),scale(L,2)),L=>add(mul(D,sub(B,scale(L,2))),Z),L=>sub(mul(D,sub(B,scale(L,2))),Z)]){
    f=Copr.restrict(f,v.map(eq));if(f.length===1)break;
   }
   f=Copr.drop(f,[...bad,...col]);if(f.length!==1)rows.push({p:key(A.squarefree(f)),i,j,k});
 }
 const base=rows.filter(z=>!z.p).length,atoms=E.atoms(rows);
 const high=atoms.map(f=>[f,rows.filter(r=>!r.p||gcd(f,r.p.split(',').map(BigInt)).length===f.length).length]).filter(q=>q[1]>10);
 const exceptional=[];for(const f of [...high.map(q=>q[0]),...E.atoms(col.map(z=>({p:key(z)})))])for(const q of G.realRoots(f)){
   const r=G.gradeSeed({...row,F:f},q);if(r)exceptional.push({f:key(f),lambda:q.l,...r});
 }
 return {base,atoms:atoms.length,high:high.map(q=>[key(q[0]),q[1]]),contact:col.map(key),exceptional};
}
module.exports={grade};
