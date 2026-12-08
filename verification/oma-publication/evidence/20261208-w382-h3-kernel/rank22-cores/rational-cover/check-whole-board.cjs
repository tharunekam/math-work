"use strict";
function checkPhysicalWord(word,tree,caps,stats){
 const s=new Set(Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(word/2**i)%2));
 if(s.size!==23)throw Error("left rank");
 const fullAP=[];for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)fullAP.push([a,a+d,a+2*d,a+3*d]);
 if(fullAP.some(ap=>ap.every(p=>s.has(p))))throw Error("left AP");
 function visit(node,yes,no){
  stats.tree_nodes++;
  if(node[0]===1){const p=node[1]+45;if(yes.has(p)||no.has(p)||p<45||p>=90)throw Error("invalid case split");
   no.add(p);visit(node[2],yes,no);no.delete(p);yes.add(p);visit(node[3],yes,no);yes.delete(p);return;}
  if(node[0]!==0)throw Error("unexpected conflict leaf");
  const blocked=new Set(no);
  for(const ap of fullAP){const absent=ap.filter(i=>!yes.has(i));if(!absent.length)throw Error("invalid fixed set");
    if(absent.length===1&&absent[0]>=45)blocked.add(absent[0]);}
  const sum=new Uint32Array(90);let budget=0;
  for(const row of node[2]){
    const isUnit=row[0]===0;const a=isUnit?45+row[1]:row[1],d=isUnit?1:row[2],n=isUnit?1:row[3],w=row.at(-1);
    if(!Number.isSafeInteger(w)||w<=0||n>29||a+(n-1)*d>=90||d<=0)throw Error("physical range");
    for(let i=0;i<n;i++)sum[a+i*d]+=w;
    budget+=w*caps[n];stats.maximum_weight=Math.max(stats.maximum_weight,w);
  }
  let credit=0;for(const p of yes)credit+=sum[p];
  let available=0;for(let p=45;p<90;p++)if(!yes.has(p)&&!blocked.has(p)){if(sum[p]<1000)throw Error("right coefficient");available++;}
  const cap=1000*(18-(yes.size-23));
  if(budget-credit!==node[1]||cap<=budget-credit)throw Error("integer margin failed");
  stats.witnesses++;stats.cells+=90;stats.least_integer_margin=Math.min(stats.least_integer_margin,cap-(budget-credit));stats.largest_budget=Math.max(stats.largest_budget,budget);
 }
 visit(tree,s,new Set());stats.tested++;
}
module.exports={checkPhysicalWord};
