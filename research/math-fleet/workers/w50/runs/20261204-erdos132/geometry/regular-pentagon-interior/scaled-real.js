'use strict';
function scaledPentagonReal(K,F,boxes){
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,all=K.descriptors(),by=new Map(all.map(z=>[z.id.join(),z])),L=all.reduce((l,z)=>l/gcd(l,z.d)*z.d,1n),old=K.K.map(p=>K.scale(p,K.C(L*L)));
 const convert=z=>z.xy.map(p=>K.scale(p,K.C(L/z.d))),center=[[],[]];
 return function grade(atom,index){
  const f=atom.f.split(',').map(BigInt),bs=boxes(f,F,100),{c,add,sub,mul,div,sqrt,overlap}=bs,g=div(sub(sqrt(c(5)),c(1)),c(2)),totals=[];
  for(const [root,t] of bs.boxes.entries()){const field=bs.field(t),cache=new Map();
   function at(p){let z=c(0);for(let i=p.length-1;i>=0;i--)z=add(mul(z,t),add(c(p[i][0]),mul(c(p[i][1]),g)));return z;}
   function isZero(p){if(!p.length)return true;const key=p.map(w=>w.join(',')).join(':');if(cache.has(key))return cache.get(key);
    let value=false;if(field.sign(K.norm(p))===0){const A=p.map(w=>w[0]),B=p.map(w=>w[1]),trim=q=>{while(q.length&&!q.at(-1))q.pop();return q;};const b=field.sign(trim(B.slice()));value=b===0?field.sign(trim(A.slice()))===0:field.sign(trim(A.map((a,i)=>2n*a-B[i])))===-b;}cache.set(key,value);return value;}
   function value(p){return {p,iv:at(p)};}function eq(x,y){return overlap(x.iv,y.iv)&&isZero(K.sub(x.p,y.p));}
   const baseCols=old.map(value);if(baseCols.some((v,i)=>isZero(v.p)||baseCols.slice(0,i).some(w=>eq(v,w)))){totals.push({root,lowerPalette:true});continue;}
   const pts=[...atom.ids.map(id=>convert(by.get(id.join()))),center],caseRows=[];
   for(const type of [[0,1,2],[0,1,3]]){const anchors=[0,1,2,3,4].map(j=>K.pg(j,false,L)).concat(type.map(j=>K.pg(j,true,L)));
    const pos=anchors.map(t=>t.map(value)),extra=[],hues=baseCols.slice();
    const label=p=>{const w=value(p),i=hues.findIndex(v=>eq(v,w));if(i>=0)return i;hues.push(w);return hues.length-1;};
    for(const q of pts){const coordinate=q.map(value);if(pos.some(p=>eq(p[0],coordinate[0])&&eq(p[1],coordinate[1])))continue;
     const colors=anchors.map(a=>label(K.distance(q,a))),fresh=[...new Set(colors.filter(v=>v>=7))];if(fresh.length>1)continue;pos.push(coordinate);extra.push({q,f:fresh[0]??-1,colors});}
    const edges=extra.map((v,i)=>extra.slice(0,i).map(w=>label(K.distance(v.q,w.q))));
    const active=new Set([-1,...extra.map(x=>x.f),...edges.flat().filter(x=>x>=7)]);let max=0;const large=new Map();
    for(const h of active){const keep=extra.flatMap((x,i)=>x.f<0||x.f===h?[i]:[]);
     function rec(chosen,more){max=Math.max(max,chosen.length);if(chosen.length>=9){const id=chosen.join(',');if(!large.has(id))large.set(id,chosen);}
      for(let i=0;i<more.length;i++){if(chosen.length+more.length-i<Math.min(9,max+1))break;const v=more[i];rec([...chosen,v],more.slice(i+1).filter(j=>edges[j][v]<7||edges[j][v]===h));}}
     rec([],keep);}
    const rare={};if(large.size){const base=[];for(let i=0;i<8;i++)for(let j=0;j<i;j++)base.push(label(K.distance(anchors[i],anchors[j])));
     for(const set of large.values()){const counts=new Map(),take=x=>counts.set(x,(counts.get(x)||0)+1);base.forEach(take);for(let i=0;i<set.length;i++){extra[set[i]].colors.forEach(take);for(let j=0;j<i;j++)take(edges[set[i]][set[j]]);}const n=8+set.length,k=[...counts.values()].filter(t=>t<=n).length;rare[k]=(rare[k]||0)+1;}}
    caseRows.push({type,extra:extra.length,maximum:8+max,large:large.size,rare});
   }totals.push({root,cases:caseRows});
  }return {index,f:atom.f,totals};
 };
}
module.exports={scaledPentagonReal};
