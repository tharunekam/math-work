'use strict';
function hexagonalThreeOddRays(K,P) {
 const {O,I,C,k,add,mul}=K,{scale,plus,minus,trim}=P,out=[];
 for(const [x,y] of [[3,1],[0,2],[-3,1]]) {
  const Q=[[I],trim([O,C(x)]),trim([O,C(y)]),[O,O,C(12)]],L=K.labels.slice(0,3).map(v=>[v[0]]);
  for(const p of K.pins){const v=minus(plus(scale(Q[0],C(4)),Q[3]),scale(plus(scale(Q[1],p[0]),scale(Q[2],mul(k,p[1]))),C(2)));if(!L.some(h=>!minus(h,v).length))L.push(v);}
  L.push([O,O,C(36)]);if(L.length!==7)throw Error('odd-ray spectrum');
  out.push({name:'three-odd-'+x+'-'+y,Q,L,axis:true,ban:[Q[0],...L,...L.flatMap((a,i)=>L.slice(0,i).map(b=>minus(a,b)))]});
 }return out;
}
module.exports={hexagonalThreeOddRays};
