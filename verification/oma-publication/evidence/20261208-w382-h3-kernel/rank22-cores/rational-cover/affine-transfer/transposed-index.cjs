"use strict";
function makeTemplateIndex(templates, top) {
 const priorities=new Set(top);
 const ordered=[...priorities,...templates.map((_,i)=>i).filter(i=>!priorities.has(i))];
 const count=ordered.length;
 const vectors=new Int32Array(10*512*count);
 const budget=new Int32Array(count);
 for(let i=0;i<count;i++){
   const original=templates[ordered[i]]; budget[i]=original.budget;
   for(let j=0;j<5*512;j++){
     vectors[j*count+i]=-original.credit[j];
     vectors[(5*512+j)*count+i]=original.deficit[j];
   }
   original.credit=null;original.deficit=null;
 }
 return {find(x,y,goal) {
   const a=x[0]*count,b=(512+x[1])*count,c=(1024+x[2])*count,d=(1536+x[3])*count,e=(2048+x[4])*count;
   const f=(2560+y[0])*count,g=(3072+y[1])*count,h=(3584+y[2])*count,j=(4096+y[3])*count,k=(4608+y[4])*count;
   const threshold=(goal+1)*1000;
   for(let i=0;i<count;i++){
     const numerator=budget[i]+vectors[a+i]+vectors[b+i]+vectors[c+i]+vectors[d+i]+vectors[e+i]
           +vectors[f+i]+vectors[g+i]+vectors[h+i]+vectors[j+i]+vectors[k+i];
     if(numerator<threshold)return [ordered[i],threshold-numerator];
   }
   return null;
 }};
}
module.exports={makeTemplateIndex};
