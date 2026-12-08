'use strict';
function gradeLowBank(bank){
 const {out,dist,color,oiv}=bank,vals=oiv.slice(),idx=out.map((p,i)=>out.slice(0,i).map(q=>{const k=vals.length;vals.push(dist(p.iv,q.iv));return k;})),cols=color(vals),edges=idx.map(row=>row.map(i=>cols[i])),known=new Set(cols.slice(0,2)),hues=new Map(),branches=[],size={},low={},large=[];
 function search(p,start,k){branches.push(p.length);size[p.length]=(size[p.length]||0)+1;if(p.length>=17)large.push(p.slice());if(k.size<=5){const h=[...k].sort((a,b)=>a-b).join(',');low[p.length]=(low[p.length]||0)+1;if(!hues.has(h))hues.set(h,{palette:[...k].sort((a,b)=>a-b),max:p.length});else hues.get(h).max=Math.max(hues.get(h).max,p.length);}
 for(let i=start;i<out.length;i++){const v=new Set(k);for(const j of p){v.add(edges[i][j]);if(v.size>8)break;}if(v.size<=8)search([...p,i],i+1,v);}}
 search([0,1,2,3,4],5,known);return {positions:out.length,classes:new Set(cols).size,subsets:branches.length,size,low,hues:[...hues.values()],large};
}
module.exports={gradeLowBank};
