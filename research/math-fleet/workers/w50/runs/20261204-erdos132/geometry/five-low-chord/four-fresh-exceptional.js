'use strict';
function resolveFourFresh(data,S,indexed,model,chartMod,cap,gradeFixed,gradeGlobal,fiberGrade,order,gap) {
 const {K,P}=data,{C,O,zero,sub,mul,add}=K,out=[];
 for(const u of indexed){let f=S.supports[u.si];const original=f.map(a=>a.map(String));if(JSON.stringify(original)!==JSON.stringify(u.support))throw Error('changed support order');
  const cases=[],choose=(a,b)=>{const l=[sub(O,a),b],h=P.gcd(f,l);if(h.length!==2)return;
   const r=gradeFixed(data,gradeGlobal,a,b);cases.push({a:a.map(String),b:b.map(String),...r});f=P.quot(f,h);};
  if(K.d===1&&f.length>2){for(let b=1;b<=12&&f.length>2;b++)for(let a=-36;a<=36&&f.length>2;a++)choose(C(a),C(b));}
  if(f.length===2)choose(sub(O,f[0]),f[1]);
  const residual=f.length>1?fiberGrade(data,{...S,supports:[f]},order,gap,model,chartMod,cap):null;
  out.push({index:u.si,original,cases,residual});
 }
 return out;
}
module.exports={resolveFourFresh};