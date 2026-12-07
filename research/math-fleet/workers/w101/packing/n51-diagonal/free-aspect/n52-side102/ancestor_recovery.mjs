// Contract area-preserving donor inventories symbolically, then expand only a
// parent for which actual coordinates have been found. Contraction alone is
// never treated as evidence that the smaller-inventory square is realizable.
export function ancestorsForMask(hex,rules,upper=101,maxStates=20000){
 const bits=k=>1n<<BigInt(k-1),root=BigInt('0x'+hex),seen=new Map([[hex,0]]);
 const rr=rules.map(([k,h,T],i)=>({k,a:bits(k),b:BigInt('0x'+h),len:T.length,id:i})).filter(r=>r.k<=upper&&r.len>1);
 const nodes=[{m:root,from:-1,rule:-1,order:root.toString(2).replaceAll('0','').length}];
 for(let i=0;i<nodes.length&&nodes.length<maxStates;i++){const p=nodes[i];for(const r of rr){
  if(p.m&r.a||(p.m&r.b)!==r.b)continue;const m=(p.m^r.b)|r.a,h=m.toString(16);
  if(seen.has(h))continue;seen.set(h,nodes.length);nodes.push({m,from:i,rule:r.id,order:p.order-r.len+1});
 }}
 return {partial:nodes.length>=maxStates,nodes:nodes.map(n=>({...n,m:n.m.toString(16)}))};
}
export function expandAncestor(tiles,nodes,index,rules){
 for(let j=index;j>0;j=nodes[j].from){
  const [k,hex,child]=rules[nodes[j].rule],p=tiles.find(t=>t[0]===k);if(!p)throw Error('Parent rectangle absent');
  const [,x,y,w]=p,parts=child.map(([u,a,b,c,d])=>w===k?[u,x+a,y+b,c,d]:[u,x+b,y+a,d,c]);
  tiles=tiles.filter(t=>t!==p).concat(parts);
 }return tiles;
}
