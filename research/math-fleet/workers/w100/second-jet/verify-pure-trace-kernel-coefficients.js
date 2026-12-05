// Exact coefficient review of the all-dimensional pure-trace kernel derivation.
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


function coefficient(polynomial, variableId, degree) {
  const result = zero();
  for (const [monomial,value] of polynomial) {
    const ids = monomial ? monomial.split(",").map(Number) : [];
    if (ids.filter(i => i === variableId).length === degree)
      result.set(ids.filter(i => i !== variableId).join(","),value);
  }
  return result;
}
function compare(a,b,label) {
  if (sub(a,b).size) throw Error(label);
  checkCount++;
}
const reports=[];
for(let n=2;n<=5;n++){
 const m=n-1, b=m;
 for(const mode of ["full","first_zero","reduced"]){
  const before=checkCount;
  variableIndex=n;
  const u=Array.from({length:m},(_,i)=>variable(i));
  const v=[...u,variable(b)], eb=Array.from({length:n},(_,i)=>constant(i===b?1:0));
  const Jcoeff=new Map();
  for(let w=0;w<n;w++)for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
   const count=[i,j,k].filter(a=>a===b).length;
   const killed=mode==="first_zero" ? w===b&&count>=2 :
      mode==="reduced" ? (w===b&&count>=1)||count===3 : false;
   Jcoeff.set([w,i,j,k].join(","),killed?zero():variable(variableIndex++));
  }
  const J=(w,i,j,k)=>Jcoeff.get([w,...[i,j,k].sort((a,b)=>a-b)].join(","));
  const C=(x,y)=>vAdd(vScale(x[b],y),vScale(y[b],x),vScale(dot(x,y),eb));
  const applyJ=(w,x,y)=>Array.from({length:n},(_,i)=>
    add(...w.flatMap((wa,l)=>x.flatMap((xa,j)=>y.map((ya,k)=>
      multiply(J(l,i,j,k),multiply(wa,multiply(xa,ya))))))));
  const F=C(v,v), G=applyJ(v,v,v);
  const Q=vAdd(vScale(constant(2),C(v,G)),vScale(constant(5),applyJ(F,v,v)),
    vScale(constant(-4),applyJ(v,v,F)));
  if(mode==="full"){
   for(let i=0;i<m;i++)compare(coefficient(Q[i],b,4),scale(5,J(b,i,b,b)),"t4 transverse");
   compare(coefficient(Q[b],b,4),scale(9,J(b,b,b,b)),"t4 axial");
  }else if(mode==="first_zero"){
   for(let i=0;i<m;i++)compare(coefficient(Q[i],b,3),
      scale(14,add(...u.map((uj,j)=>multiply(J(b,i,j,b),uj)))),"t3 transverse");
   compare(coefficient(Q[b],b,3),
      scale(4,add(...u.map((uw,w)=>multiply(J(w,b,b,b),uw)))),"t3 axial");
  }else{
   const fullU=[...u,zero()], s=dot(u,u);
   const Au=applyJ(fullU,fullU,fullU).slice(0,m);
   const Ab=applyJ(eb,fullU,fullU).slice(0,m);
   const Bu=Array.from({length:m},(_,i)=>add(...u.flatMap((uw,w)=>
      u.map((uj,j)=>multiply(J(w,i,j,b),multiply(uw,uj))))));
   const Du=Array.from({length:m},(_,i)=>add(...u.map((uw,w)=>multiply(J(w,i,b,b),uw))));
   const d=dot(Du,u), Bscalar=dot(Bu,u), Ascalar=dot(Au,u), Abscalar=dot(Ab,u);
   const W0=vAdd(vScale(scale(2,Bscalar),u),
      vScale(s,vAdd(vScale(constant(5),Ab),vScale(constant(-4),Bu))));
   const W1=vAdd(vScale(constant(4),Au),vScale(scale(4,d),u),vScale(scale(-4,s),Du));
   const W2=vAdd(vScale(constant(4),Bu),vScale(constant(9),Ab));
   const axial=[
    sub(scale(2,Ascalar),scale(4,multiply(s,d))),
    add(scale(12,Bscalar),scale(2,Abscalar)),
    scale(14,d),zero(),zero()
   ];
   for(let i=0;i<m;i++)for(let degree=0;degree<=4;degree++)
    compare(coefficient(Q[i],b,degree),[W0,W1,W2,Array.from({length:m},zero),Array.from({length:m},zero)][degree][i],
      "remaining transverse coefficient");
   for(let degree=0;degree<=4;degree++)
    compare(coefficient(Q[b],b,degree),axial[degree],"remaining axial coefficient");
  }
  reports.push({dimension:n,mode,identities:checkCount-before,formal_coefficients:variableIndex-n});
 }
}
console.log(JSON.stringify({status:"passed",total_symbolic_identities:checkCount,reports},null,2));
