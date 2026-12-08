'use strict';
const P=require('./projection.js'),A=require('./one-old-axial.js'),E=require('./one-old-special.js'),{chartRoot}=require('./quadratic-fibers.js'),{realRoots}=require('./sturm.js'),{parse}=require('./group-palettes.js');
function sector(chart,axis,hues){
 const D=P.data(chart),ax=D.axes[axis],curves=[],fibers=[];
 for(const h of hues)for(let o=0;o<5;o++){
   const s=P.seed(D.old,ax,h,o);
   for(const [b,k]of A.branches(s).entries()){
     const z=E.exact(D,s,k);
     curves.push({hi:h,oi:o,bi:b,base:z.base??null,maximum:z.maximum??null,atoms:z.special?.length??0,special:z.special?.filter(t=>t.count>=11)??[]});
   }
 }
 for(const row of curves)for(const f of row.special)for(const t of realRoots(parse(f.p))){
    const result=chartRoot(chart,axis,row.hi,row.oi,row.bi,f.p,t);
    if(result.some(r=>r.bound>10))throw Error('a seventeenth point remains');
    fibers.push({h:row.hi,o:row.oi,b:row.bi,f:f.p,l:t.l,result});
 }
 return {chart,axis,curves,fibers};
}
module.exports={sector};
if(require.main===module){
 const parts=[[0,2,[0,1,2,3]],[0,3,[0,1,2,3]],[4,1,[0,2]],[4,4,[0,2]]],expected=require('./quadratic-axial-receipt.json');
 for(const [j,args] of parts.entries()) {
   const z=sector(...args);
   if(JSON.stringify(z)!==JSON.stringify(expected[j]))throw Error('changed axial receipt');
   console.log(JSON.stringify({chart:z.chart,axis:z.axis,curves:z.curves.length,fibers:z.fibers.length,maximum:Math.max(0,...z.fibers.flatMap(x=>x.result.map(r=>r.bound??0)))}));
 }
}
