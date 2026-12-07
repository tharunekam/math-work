"use strict";
const {generateForest,optimalForest}=require("./sharp-full-depth.cjs");
function exhaustiveHistories(cap) {
  function isPrime(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true;}
  const roots=[13,19,31,43], support=new Set(roots), recipes=[];
  for(let p=47;p<=cap;p+=2){
    if(!isPrime(p))continue;
    let m=p+1,k=0,j=0;
    while(m%2===0){m/=2;k++;}
    while(m%3===0){m/=3;j++;}
    if(j>2)continue;
    const ordinary=[];let valid=true;
    for(let q=5;q*q<=m;q+=2)if(m%q===0){ordinary.push(q);m/=q;if(m%q===0){valid=false;break;}}
    if(valid){if(m>1)ordinary.push(m);recipes.push({p,j,ordinary});}
  }
  let length=0,count=0,visited=0;
  function visit(begin,threes,depth) {
    visited++;
    if(depth>length){length=depth;count=1;}else if(depth===length)count++;
    for(let i=begin;i<recipes.length;i++){
      const r=recipes[i];
      if(r.j>threes||r.ordinary.some(q=>!support.has(q)))continue;
      r.ordinary.forEach(q=>support.delete(q));support.add(r.p);
      visit(i+1,threes-r.j,depth+1);
      support.delete(r.p);r.ordinary.forEach(q=>support.add(q));
    }
  }
  visit(0,2,0);
  return {cap,visited,maximum:length,maximizers:count};
}
const answers=[];
for (const n of [128,257,617,1000,2000,5000,10000]) {
  const graph=generateForest(n), rows=[...graph.nodes].map(([p,r])=>[p,r.k??0,r.j??0,r.parents,Number(r.mask),r.cost,r.size]);
  const packed=optimalForest(rows,n,graph.origins);
  const direct=exhaustiveHistories(n);
  if (packed.max!==direct.maximum||packed.maximizerCount!==String(direct.maximizers)) throw Error("Disagreement for "+n);
  answers.push(direct);
}
process.stdout.write(JSON.stringify(answers,null,2)+"\n");
