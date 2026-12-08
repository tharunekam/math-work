'use strict';
const P=require('./projection.js'),A=require('./one-old-axial.js');
const {C,T,add,sub,mul,prim,quo,gcd,without,seed,data}=P;
const {banned,branches,squarefree,rowEquations}=A;
const {drop,restrict}=require('./coprime-filter.js');

function lowOrder(chart){
  const n=chart===0?10:4,ts=[C(2),T],out=[];
  for(let j=1;j<=n;j++){
    if(j>=2)ts.push(sub(mul(T,ts[j-1]),ts[j-2]));
    out.push(sub(C(2),ts[j]));if(chart===4)out.push(add(C(2),ts[j]));
  }
  return out;
}
function atoms(rows){
  let arr=[];
  for(const s of new Set(rows.map(r=>r.p).filter(Boolean))){
    let Q=s.split(',').map(BigInt),next=[];
    for(const A of arr){
      if(Q.length<2){next.push(A);continue}
      const g=gcd(Q,A);
      if(g.length<2)next.push(A);
      else {next.push(g);const rem=quo(A,g);if(rem.length>1)next.push(rem);Q=quo(Q,g)}
    }
    if(Q.length>1)next.push(Q);arr=next;
  }
  return arr;
}

function exact(D,S,b){
  const ban=[...banned(D,S,b),...lowOrder(D.chart)];
  if(ban.some(f=>f.length===0))return {impossible:true};
  let rows=[];
  for(let a=0;a<8;a++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
    const {radial,pins}=rowEquations(D,S,b,[a,j,k].map(i=>S.values[i]));
    let F=drop(radial(),ban);
    if(F.length===1)continue;
    for(const f of pins){
      const alternatives=f();
      F=restrict(F,F.length?alternatives:alternatives.map(v=>drop(v,ban)));
      if(F.length===1)break;
    }
    if(F.length!==1)rows.push({tuple:[a,j,k],p:squarefree(F).join(',')});
  }
  const base=rows.filter(r=>r.p==='').length;
  const special=atoms(rows).map(A=>({p:A.join(','),count:rows.filter(r=>!r.p||gcd(A,r.p.split(',').map(BigInt)).length===A.length).length}));
  return {base,maximum:Math.max(base,...special.map(z=>z.count)),special,rows};
}
module.exports={exact,lowOrder,atoms};
