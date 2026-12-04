"use strict";
function completeC5Catalog(){
 const N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136],V=Array.from({length:16},(_,i)=>i),ALL=65535,bits=s=>V.filter(i=>s>>i&1),ck=(p,m)=>{if(!p)throw Error(m)};
 ck(N.reduce((a,n)=>a+bits(n).length,0)===82,"edge count");for(let i of V)for(let j of bits(N[i]))ck(!(N[i]&N[j]),"triangle free");
 const rec=[],valid=new Set(),counts={};
 for(let S=0;S<=ALL;S++){
  const byrow=new Map();for(let v of bits(S))byrow.set(N[v]&S,(byrow.get(N[v]&S)||0)|(1<<v));
  if(byrow.size!==5)continue;
  const classes=[...byrow.values()].sort((a,b)=>a-b),g=classes.map(a=>classes.map((b,j)=>[b,j]).filter(([b])=>N[bits(a)[0]]&b).map(x=>x[1]));
  if(g.some(a=>a.length!==2))continue;
  const order=[0,g[0][0]];
  while(order.length<5){const p=order[order.length-2],q=order[order.length-1],t=g[q].find(x=>x!==p);if(order.includes(t))break;order.push(t);}
  if(order.length!==5||!g[order[4]].includes(order[0]))throw Error("noncycle quotient");
  const c=order.map(i=>classes[i]),color=V.map(v=>c.findIndex(k=>k>>v&1));
  for(let i of bits(S))for(let j of bits(S))ck(!!(N[i]>>j&1)===([1,4].includes((color[j]-color[i]+5)%5)),"complete iff");
  const extension=V.map(v=>{if(S>>v&1)return color[v];const touched=c.map((m,i)=>[m,i]).filter(([m])=>m&N[v]).map(x=>x[1]);const x=V.slice(0,5).find(a=>touched.every(b=>[1,4].includes((a-b+5)%5)));ck(x!==undefined,"extension must exist");return x;});
  rec.push({support:S,classes:c,bad_vertex_assignment:extension});valid.add(S);counts[bits(S).length]=(counts[bits(S).length]||0)+1;
 }
 ck(JSON.stringify(counts)===JSON.stringify({5:158,6:474,7:476,8:183,9:20}),"catalog counts");
 const maximal=rec.filter(r=>bits(ALL^r.support).every(v=>!valid.has(r.support|(1<<v))));
 for(let r of rec)ck(maximal.some(x=>(r.support&x.support)===r.support),"maximal cover");
 return {neighbor_masks:N,ordered_edge_convention:true,all_complete_c5_support_count:rec.length,counts,maximal_count:maximal.length,maximal,all_supports:rec,target_verified:false,scope:"Finite induced complete-C5-blowup catalog, not the external alpha=2/5 equality classification itself."};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(completeC5Catalog(),null,2));
