const run = function(){
 const mod=x=>(x%3+3)%3, dot=(v,w)=>mod(v.reduce((s,x,i)=>s+x*w[i],0)), wt=v=>v.filter(x=>x).length;
 const V=Array.from({length:729},(_,i)=>Array.from({length:6},(_,j)=>Math.floor(i/3**(5-j))%3));
 const proj=V.filter(v=>v.some(Boolean)&&v.find(Boolean)===1);
 const norm=v=>v.map(x=>mod(x*v.find(Boolean))).join("");
 const a=[1,1,1,1,0,0], e=[1,1,1,1,1,1], z=[0,0,0,0,0,0];
 const G=[], K=[], dist=new Map();
 function observe(rows,typ){
  const c=new Map(); for(const u of proj){
   const x=Array.from({length:12},(_,j)=>mod(rows.reduce((s,r,i)=>s+u[i]*r[j],0)));
   if(wt(x)<4)return false;
   const k=[Number(x[6]!==0),wt(x.slice(0,6)),wt(x.slice(7))].join(",");
   c.set(k,(c.get(k)||0)+1)
  }
  const split=[...c].sort((a,b)=>a[0].localeCompare(b[0])).map(([k,v])=>[...k.split(",").map(Number),v]);
  const key=JSON.stringify(split); if(!dist.has(key))dist.set(key,{split,graph:0,kernel:0});dist.get(key)[typ]++;return true;
 }
 const candidates=proj.filter(v=>wt(v)===4&&dot(a,v)===0);
 function graph(cols,idx){
  if(cols.length===6){
   const rows=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>+(i===j)).concat(cols.map(v=>v[i])));
   if(!observe(rows,"graph"))throw Error("unexpected graph failure");
   G.push(cols.slice(1).map(v=>v.join("")).sort().join("/"));return
  }
  for(let i=idx;i<candidates.length;i++){const v=candidates[i];if(cols.every(w=>dot(v,w)===0))graph([...cols,v],i+1)}
 }
 graph([a],0);
 const B=Array.from({length:4},(_,i)=>Array.from({length:6},(_,j)=>j===i?1:j===4?2:0));
 const Q=V.filter(v=>v[5]===0&&mod(v.reduce((a,b)=>a+b,0))===0&&dot(v,v)===2);
 function quotient(images){
  if(images.length===4){const rows=[e.concat(z),z.concat(e),...B.map((v,i)=>v.concat(images[i]))];K.push(observe(rows,"kernel"));return}
  for(const v of Q)if(images.every(w=>dot(v,w)===1))quotient([...images,v])
 }
 quotient([]);
 function perm(a){return a.length===0?[[]]:a.flatMap((v,i)=>perm(a.filter((_,j)=>j!==i)).map(t=>[v,...t]))}
 const left=new Set(G),orbits=[];
 while(left.size){const rep=[...left].sort()[0],cols=rep.split("/").map(v=>v.split("").map(Number)),orb=new Set();
  for(const p of perm([0,1,2,3]))for(const q of perm([4,5]))for(const s of [1,2])for(const t of [1,2]){
   const pi=p.concat(q),sg=[1,1,1,1,s,t];
   orb.add(cols.map(v=>norm(pi.map((j,i)=>mod(v[j]*sg[i])))).sort().join("/"))
  }
  if([...orb].some(v=>!left.has(v)))throw Error("orbit not disjoint");
  for(const v of orb)left.delete(v);orbits.push({size:orb.size,representative:rep})
 }
 return {candidate_columns:candidates.length,graph_forms:G.length,kernel_isometries:K.length,kernel_cap_forms:K.filter(Boolean).length,orbits,distributions:[...dist.values()]};
};
console.log(JSON.stringify(run(),null,2));
