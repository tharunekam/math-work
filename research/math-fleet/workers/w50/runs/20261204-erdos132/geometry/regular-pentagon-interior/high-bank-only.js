'use strict';
function highWithOnlyBank(bank,data){
 const {I}=bank.E,{c,add,sub,mul,div,overlap}=I,k=bank.E.at(bank.E.reduce([[3n,1n]])),two=c(2),pins=bank.pins;
 const [P,Q,R]=pins,A=mul(two,sub(Q[0],P[0])),B=mul(mul(k,two),sub(Q[1],P[1])),C=mul(two,sub(R[0],P[0])),D=mul(mul(k,two),sub(R[1],P[1])),det=sub(mul(A,D),mul(B,C)),out=[];
 for(const e of data.sets){const sets=e.sets.filter(q=>q.length===12);if(!sets.length)continue;if(e.palette.length!==8)throw Error('twelve-point bank leaves undetermined hue');
  const fresh=e.palette.filter(x=>!data.old.includes(x)),matches=[];
  for(const i of fresh)for(const j of fresh)for(const l of fresh){if(new Set([i,j,l]).size<3)continue;const a=data.hulls[i],u=sub(a,data.hulls[j]),v=sub(a,data.hulls[l]),xy=[div(sub(mul(D,u),mul(B,v)),det),div(sub(mul(A,v),mul(C,u)),det)];
   if(!overlap(bank.dist(xy,P),a))continue;const spokes=pins.map(p=>bank.dist(xy,p));if(!spokes.every(z=>fresh.some(t=>overlap(z,data.hulls[t]))))continue;matches.push([i,j,l]);}
  out.push({palette:e.palette,sets:sets.length,highTriples:matches});
 }return out;
}
module.exports={highWithOnlyBank};
