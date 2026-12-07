function rankOne(p,u,detail=false){
 const mod=x=>(x%p+p)%p,E=[0,1,p-1],sg=([a,b])=>{a=mod(a);b=mod(b);return (a||b)>p/2?[mod(-a),mod(-b)]:[a,b];},key=([a,b])=>a*p+b,rows=new Map();
 for(let a=0;a<p;a++)for(const e of E){const b=mod(e-a*u);if(!a&&!b)continue;let v=sg([a,b]),k=key(v);
   rows.set(k,[[a,b],[a,b+a],[a,b-a],[b,-a]].map(x=>key(sg(x))));}
 const r=[...rows.values()],edges=r.flatMap(x=>[x,x]),mate=new Map;
 function extend(i,seen){for(const x of edges[i])if(!seen.has(x)){seen.add(x);if(!mate.has(x)||extend(mate.get(x),seen)){mate.set(x,i);return true;}}return false;}
 let matched=0;for(let i=0;i<edges.length;i++)if(extend(i,new Set()))matched++;
 if(matched===edges.length||!detail)return {p,u,sources:r.length,matched};
 const visited=new Set(),queue=[],used=new Set(mate.values());for(let i=0;i<edges.length;i++)if(!used.has(i)){queue.push(i);visited.add(i);}
 for(let j=0;j<queue.length;j++)for(const k of edges[queue[j]]){const i=mate.get(k);if(i===undefined)throw Error('missed path');if(!visited.has(i)){visited.add(i);queue.push(i);}}
 const indices=[...new Set(queue.map(i=>Math.floor(i/2)))],keys=[...rows.keys()];
 return {p,u,sources:r.length,matched,B:indices.map(i=>[Math.floor(keys[i]/p),keys[i]%p]),N:new Set(indices.flatMap(i=>r[i])).size};
}
function check(){
 const rows=[];for(const p of [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,127,257])for(let u=0;u<p;u++){
   const r=rankOne(p,u,true),pass=p>=7&&u!==0&&u!==1&&u!==p-1;
   if((r.matched===2*r.sources)!==pass||(!pass&&r.N>=2*r.B.length))throw Error('wrong rank-one criterion '+[p,u]);
   rows.push([p,u,r.sources,r.matched,r.B?.length||0,r.N||0]);
 }
 return rows;
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={rankOne,check};
