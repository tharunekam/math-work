// Exact residual identities for the homogeneous quartic degree bound.
const zero=()=>new Map;
const constant=a=>a?new Map([['',BigInt(a)]]):zero();
const variable=i=>new Map([[String(i),1n]]);
const add=(...ps)=>{const out=zero();for(const p of ps)for(const [m,c] of p)out.set(m,(out.get(m)||0n)+c);for(const [m,c] of out)if(c===0n)out.delete(m);return out};
const scale=(a,p)=>new Map([...p].map(([m,c])=>[m,BigInt(a)*c]).filter(([,c])=>c));
const sub=(p,q)=>add(p,scale(-1,q));
const multiply=(p,q)=>{const out=zero();for(const [m,c] of p)for(const [n,d] of q){const ids=[...(m?m.split(','):[]),...(n?n.split(','):[])].map(Number).sort((a,b)=>a-b).join(',');out.set(ids,(out.get(ids)||0n)+c*d)}for(const [m,c] of out)if(!c)out.delete(m);return out};
let variableIndex=0,checkCount=0;
const dot=(a,b)=>add(...a.map((v,i)=>multiply(v,b[i])));
const vAdd=(...as)=>as[0].map((_,i)=>add(...as.map(a=>a[i])));
const vScale=(s,a)=>a.map(v=>multiply(s,v));
function derivative(p,variableId){
 const out=zero();
 for(const [monomial,coefficient] of p){
  const ids=monomial?monomial.split(',').map(Number):[];
  const count=ids.filter(i=>i===variableId).length;
  if(count){ids.splice(ids.indexOf(variableId),1);out.set(ids.join(','),coefficient*BigInt(count));}
 }
 return out;
}
const matVec=(M,v)=>M.map(row=>dot(row,v));
const transpose=M=>M[0].map((_,j)=>M.map(row=>row[j]));
const compare=(p,q)=>{if(sub(p,q).size)throw Error('symbolic identity failed');checkCount++};

function monomials(n,k,start=0){
 if(k===0)return [[]];
 const out=[];
 for(let i=start;i<n;i++)for(const rest of monomials(n,k-1,i))out.push([i,...rest]);
 return out;
}
function homogeneousField(n,k){
 const x=Array.from({length:n},(_,i)=>variable(i)),v=Array.from({length:n},(_,i)=>variable(n+i));
 variableIndex=2*n;
 const powers=monomials(n,k),triples=monomials(n,3),entries=new Map;
 for(const triple of triples){
  const p=add(...powers.map(ids=>multiply(variable(variableIndex++),ids.reduce((a,i)=>multiply(a,x[i]),constant(1)))));
  entries.set(triple.join(','),p);
 }
 const C=(i,j,l)=>entries.get([i,j,l].sort((a,b)=>a-b).join(','));
 const J=w=>(i,j,l)=>derivative(C(i,j,l),w);
 const apply=(T,a,b)=>Array.from({length:n},(_,i)=>add(...a.flatMap((p,j)=>b.map((q,l)=>multiply(T(i,j,l),multiply(p,q))))));
 const field=apply(C,x,x),B=transpose(Array.from({length:n},(_,w)=>apply(J(w),x,x)));
 const L=transpose(Array.from({length:n},(_,w)=>apply(C,x,Array.from({length:n},(_,i)=>constant(i===w?1:0)))));
 const A=matVec(transpose(B),x);
 const E=Array.from({length:n},(_,w)=>Array.from({length:n},(_,u)=>dot(x,apply((i,j,l)=>derivative(derivative(C(i,j,l),w),u),x,x))));
 const rawQ=z=>{
  const F=apply(C,z,z),Jz=(i,j,l)=>add(...z.map((a,w)=>multiply(a,J(w)(i,j,l)))),JF=(i,j,l)=>add(...F.map((a,w)=>multiply(a,J(w)(i,j,l))));
  return vAdd(vScale(constant(2),apply(C,z,apply(Jz,z,z))),vScale(constant(5),apply(JF,z,z)),vScale(constant(-4),apply(Jz,z,F)));
 };
 const diagonal=p=>{
  const out=zero();
  for(const [monomial,coefficient] of p){
   const ids=monomial?monomial.split(',').map(Number):[];
   const key=ids.map(i=>i>=n&&i<2*n?i-n:i).sort((a,b)=>a-b).join(',');
   out.set(key,(out.get(key)||0n)+coefficient);
  }
  for(const [key,c]of out)if(!c)out.delete(key);
  return out;
 };
 return {x,v,C,J,apply,F:field,B,L,A,E,rawQ,diagonal,variables:variableIndex-2*n};
}
const reports=[];
for(let k=1;k<=4;k++)for(let n=1;n<=2;n++){
 const before=checkCount,{x,v,F,B,L,A,E,rawQ,diagonal,variables}=homogeneousField(n,k);
 const DF=F.map(p=>x.map((_,j)=>derivative(p,j))),phi=dot(x,F),hessian=x.map((_,i)=>x.map((_,j)=>derivative(derivative(phi,i),j)));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  compare(derivative(A[i],j),add(scale(3,B[j][i]),E[i][j]));
  compare(DF[i][j],add(B[i][j],scale(2,L[i][j])));
 }
 const R0=rawQ(x),BF=matVec(B,F),LF=matVec(L,F),EF=matVec(E,F),BTA=matVec(transpose(B),A),BTF=matVec(transpose(B),F);
 for(let i=0;i<n;i++){
  compare(matVec(B,x)[i],scale(k,F[i]));
  compare(R0[i],add(scale(5,BF[i]),scale(-2*k,LF[i])));
 }
 const alpha=sub(scale(5,dot(A,F)),scale(2*k,dot(F,F)));
 compare(dot(x,R0),alpha);
 const raw=rawQ(v);
 const R1=x.map((_,w)=>dot(x,raw.map(q=>diagonal(derivative(q,w)))));
 for(let i=0;i<n;i++)compare(R1[i],add(scale(5,EF[i]),scale(5,BTA[i]),scale(2-4*k,BTF[i])));
 const u=dot(A,BF),t=dot(F,BF),e=dot(F,EF),R1F=dot(R1,F);
 const derivativeAlpha=add(...F.map((p,i)=>multiply(p,derivative(alpha,i))));
 compare(add(scale(k,sub(derivativeAlpha,R1F)),scale(5,dot(A,R0)),scale(-4*k,dot(F,R0))),sub(scale(25,u),scale(7*k,t)));
 const HessFF=dot(F,matVec(hessian,F));
 compare(sub(scale(25*k,HessFF),scale((k+5)*(13*k+75),t)),add(scale(5*k,R1F),scale(-k,sub(scale(25,u),scale(7*k,t))),scale(-75,dot(R0,F))));
 reports.push({dimension:n,degree:k,coefficient_variables:variables,checked_identities:checkCount-before});
}
const K=variable(variableIndex++),one=constant(1),three=constant(3),fifteen=constant(15);
const K2=multiply(K,K),K3=multiply(K2,K);
const lhs=multiply(add(scale(26,K2),scale(245,K),constant(375)),add(K,three));
const rhs=multiply(add(K,one),multiply(add(scale(7,K),constant(75)),add(scale(2,K),fifteen)));
compare(sub(lhs,rhs),scale(6,multiply(K,multiply(sub(K,three),add(scale(2,K),fifteen)))));
const receipt={status:'passed',reports,total_symbolic_identities:checkCount};
if(typeof module!=='undefined')module.exports=receipt;
if(typeof console!=='undefined')console.log(JSON.stringify(receipt));
