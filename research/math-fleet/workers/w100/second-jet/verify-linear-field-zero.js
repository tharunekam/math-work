// Exact polynomial replay for the all-dimensional linear-field proof.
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
const reports=[];
for(let n=1;n<=3;n++){
 const checksBefore=checkCount;
 variableIndex=n;
 const v=Array.from({length:n},(_,i)=>variable(i)), entries=new Map;
 for(let w=0;w<n;w++)for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)entries.set([w,i,j,k].join(','),variable(variableIndex++));
 const J=(w,i,j,k)=>entries.get([w,...[i,j,k].sort((a,b)=>a-b)].join(','));
 const apply=(w,x,y)=>Array.from({length:n},(_,i)=>add(...x.flatMap((a,j)=>y.map((b,k)=>multiply(J(w,i,j,k),multiply(a,b))))));
 const B=transpose(Array.from({length:n},(_,w)=>apply(w,v,v)));
 const G=matVec(B,v),A=matVec(transpose(B),v);
 const L=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>add(...v.flatMap((a,w)=>v.map((b,k)=>multiply(J(w,i,j,k),multiply(a,b)))))));
 const DG=G.map(p=>v.map((_,j)=>derivative(p,j)));
 const phi=dot(v,G);
 for(let i=0;i<n;i++){
  for(let j=0;j<n;j++){
   compare(derivative(A[i],j),scale(3,B[j][i]));
   compare(DG[i][j],add(B[i][j],scale(2,L[i][j])));
  }
  compare(derivative(phi,i),add(A[i],scale(3,G[i])));
 }
 const Q=transpose(Array.from({length:n},(_,w)=>{
  const F=B.map(row=>row[w]);
  return vAdd(vScale(constant(2),apply(w,v,G)),vScale(constant(5),matVec(B,F)),vScale(constant(-4),matVec(L,F)));
 }));
 const alpha=add(scale(5,dot(A,G)),scale(-2,dot(G,G)));
 for(let w=0;w<n;w++)compare(dot(v,Q.map(row=>row[w])),dot(vAdd(vScale(constant(5),A),vScale(constant(-2),G)),B.map(row=>row[w])));
 const Qv=matVec(Q,v),BG=matVec(B,G),DGG=matVec(DG,G);
 for(let i=0;i<n;i++)compare(add(DGG[i],Qv[i]),scale(6,BG[i]));
 compare(dot(v,Qv),alpha);
 const u=dot(A,BG),t=dot(G,BG);
 const differentiate=add(...G.map((g,i)=>multiply(g,derivative(alpha,i))));
 compare(add(differentiate,scale(5,dot(A,Qv)),scale(-4,dot(G,Qv))),add(scale(30,u),scale(-9,t)));
 compare(dot(v,matVec(Q,G)),add(scale(5,u),scale(-2,t)));
 compare(sub(scale(6,add(scale(5,u),scale(-2,t))),add(scale(30,u),scale(-9,t))),scale(-3,t));
 reports.push({dimension:n,formal_jet_variables:entries.size,checked_identities:checkCount-checksBefore});
}
const receipt={status:'passed',dimensions:reports,total_symbolic_identities:checkCount,arithmetic:'sparse integer polynomials'};
if(typeof console!=='undefined')console.log(JSON.stringify(receipt));
if(typeof module!=='undefined')module.exports=receipt;
