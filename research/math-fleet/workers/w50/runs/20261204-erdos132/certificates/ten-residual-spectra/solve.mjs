import {terms} from "./polynomials.mjs";
import {modular,exact} from "./echelon.mjs";

export function solve(pattern,solutions,fieldOps){
  const data=terms(pattern,solutions,fieldOps);
  const {k,mon,gcd,product,factors,minor,relations,packed}=data;
  const low=relations(1),square=relations(2),degree=data.degree.reduce((a,b)=>a+b,0);
  if(low.pivots.length!==degree||square.pivots.length!==degree||
    square.pivots.some(j=>mon[2][j][0]!==0))throw Error("Old labels do not span the whole model algebra");
  const probe=modular(mon[3].length),bank=exact(mon[3].length,gcd),minors=[],identities=[];
  let last=0;
  for(let o=0;o<10;o++){const rows=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let l=j+1;l<10;l++)
    if(i!==o&&j!==o&&l!==o)rows.push([i,j,l]);
    for(let i=0;i<rows.length;i++)for(let j=i;j<rows.length;j++){
      if(probe.rank()===mon[3].length-degree)break;
      const v=minor(o,rows[i],rows[j]);
      if(probe.insert(v)){const t=minors.length;minors.push([o,rows[i],rows[j]]);if(!bank.insert(v,[0,t,[]]))throw Error("Rational rank failure")}
    }
    if(probe.rank()===last||probe.rank()===mon[3].length-degree)break;
    last=probe.rank();
  }
  const directRank=probe.rank();
  function grow(d,row,eq,items){
    if(d===3){if(probe.insert(row)&&!bank.insert(row,[1,eq,items]))throw Error("Dependent exact update");return}
    for(let i=items.at(-1)??0;i<k;i++)grow(d+1,product(d,row,[i,null]),eq,[...items,i]);
  }
  let pending=low.equations.map(v=>[1,v]).concat(square.equations.map(v=>[2,v]));
  while(pending.length){
    let remainder=[];
    for(const [d,v] of pending){let solved=null;
      for(let i=0;i<factors.length&&!solved;i++){
        const row=product(d,v,factors[i]);
        if(d===2){if(probe.contains(row))solved=[row,[factors[i]]];}
        else for(let j=i;j<factors.length;j++){const top=product(2,row,factors[j]);if(probe.contains(top)){solved=[top,[factors[i],factors[j]]];break}}
      }
      if(!solved){remainder.push([d,v]);continue;}
      const [lhs,away]=solved,eq=identities.length;
      identities.push({degree:d,target:packed(d,v),nonzero:away,...bank.solve(lhs)});
      grow(d,v,eq,[]);
    }
    if(remainder.length===pending.length)throw Error("Unresolved source equations "+remainder.length);
    pending=remainder;
  }
  return {palette:k,field_degrees:data.degree,linear_basis:low.pivots,
    quadratic_basis:square.pivots.map(j=>mon[2][j]),minor_rank:directRank,minors,equations:identities};
}
