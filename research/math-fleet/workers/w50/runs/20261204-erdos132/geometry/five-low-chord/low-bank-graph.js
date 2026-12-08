'use strict';
function lowChordIntervalGraph(B,points,mandatory,cap=8) {
 const {A,dist}=B,values=[],position=[];for(let i=0;i<points.length;i++){const row=[];for(let j=0;j<i;j++){row.push(values.length);values.push(dist(points[i],points[j]));}position.push(row);}
 const sorted=values.map((v,i)=>[v,i]).sort(([a],[b])=>a[0]<b[0]?-1:a[0]>b[0]?1:0),colors=[];let hi=null,label=-1;
 for(const [v,i] of sorted){if(hi===null||v[0]>hi){label++;hi=v[1];}else if(v[1]>hi)hi=v[1];colors[i]=label;}
 const edge=position.map(row=>row.map(i=>colors[i])),base=Array.from({length:mandatory},(_,i)=>i),init=new Set(base.flatMap(i=>edge[i].slice(0,i)));
 return {edge,base,init,labels:label+1};
}
function lowBankSubsetGrades(graph) {
 const {edge,base,init}=graph,maxByPalette={},maxBySize={},large=[],known=Array.from(init).sort((a,b)=>a-b);let total=0,max=base.length;
 function visit(v,h,start){total++;max=Math.max(max,v.length);const q=h.size;maxBySize[q]=Math.max(maxBySize[q]||0,v.length);if(v.length>=7){const k=[...h].sort((a,b)=>a-b).join(',');maxByPalette[k]=Math.max(maxByPalette[k]||0,v.length);}
  if(v.length>=17)large.push(v.slice());for(let i=start;i<edge.length;i++){const H=new Set(h);for(const j of v){H.add(edge[i][j]);if(H.size>8)break;}if(H.size<=8)visit([...v,i],H,i+1);}
 }visit(base,init,base.length);return {total,max,maxBySize,palettes:Object.keys(maxByPalette).length,large,maxByPalette};
}
module.exports={lowChordIntervalGraph,lowBankSubsetGrades};
