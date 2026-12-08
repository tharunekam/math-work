'use strict';
function lowBankInputs(bank){
 const {out,dist,color,oiv}=bank,vals=oiv.slice(),idx=out.map((p,i)=>out.slice(0,i).map(q=>{const k=vals.length;vals.push(dist(p.iv,q.iv));return k;})),cols=color(vals),edge=idx.map(r=>r.map(i=>cols[i])),old=cols.slice(0,2),hulls=[];
 for(let i=0;i<vals.length;i++){const j=cols[i],v=vals[i],h=hulls[j];hulls[j]=h?[h[0]<v[0]?h[0]:v[0],h[1]>v[1]?h[1]:v[1]]:v.slice();}
 const sets=new Map();function rec(p,h,start){if(p.length>=9){const k=[...h].sort((a,b)=>a-b).join(',');if(!sets.has(k))sets.set(k,[]);sets.get(k).push(p);}
  for(let i=start;i<out.length;i++){const s=new Set(h);for(const j of p){s.add(edge[i][j]);if(s.size>8)break;}if(s.size<=8)rec([...p,i],s,i+1);}}
 rec([0,1,2,3,4],new Set(old),5);
 const forbidden=new Set();for(let j=5;j<out.length;j++)if(out[j].kind.includes('double-match')||out[j].kind.includes('axial-old')){const cc=[...new Set(edge[j].slice(0,5))];if(cc.length!==3)throw Error('expected three axial spokes');for(const a of cc)for(const b of cc)if(a<b)forbidden.add(a+','+b);}
 return {edge,old,hulls,sets:[...sets].map(([k,v])=>({palette:k.split(',').map(Number),sets:v})),forbidden};
}
module.exports={lowBankInputs};
