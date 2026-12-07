const vertices=Array.from({length:17},(_,i)=>i);
const red=(x,y)=>[1,2,4,8,9,13,15,16].includes((x-y+17)%17);
const mask=vs=>vs.reduce((m,v)=>m|(1<<v),0);
const list=m=>vertices.filter(v=>(m&(1<<v))!==0);
const tris=[];
for(let i=0;i<17;i++)for(let j=i+1;j<17;j++)for(let k=j+1;k<17;k++)
  if(red(i,j)===red(i,k)&&red(i,j)===red(j,k))tris.push(mask([i,j,k]));
const good=new Uint8Array(1<<17);
for(let m=0;m<good.length;m++)good[m]=Number(tris.every(t=>(m&t)!==t));
const maximal=Array.from(good.keys()).filter(m=>good[m]&&
  vertices.every(v=>(m&(1<<v))!==0||!good[m|(1<<v)]));
const reps=[[0,1,3,4],[0,1,4,5],[0,1,3,7,8]];
const orbits=reps.map(M=>new Set(vertices.slice(1).flatMap(a=>vertices.map(b=>
 mask(M.map(x=>(a*x+b)%17))))));
const orbitUnion=new Set(orbits.flatMap(o=>Array.from(o)));
if(orbitUnion.size!==maximal.length||!maximal.every(t=>orbitUnion.has(t))||
 orbits.reduce((s,o)=>s+o.size,0)!==orbitUnion.size)throw Error('orbit partition');
const rows=M=>{const out=vertices.filter(v=>!M.includes(v));const es=M.flatMap((a,i)=>M.slice(i+1).map(b=>[a,b]));
 return out.map(v=>({v,r:es.flatMap(([a,b],i)=>red(v,a)===red(a,b)&&red(v,b)===red(a,b)?[i]:[])}));};
const certificates=reps.slice(0,2).map((M,index)=>{
 const table=rows(M),edges=index===0?[0,1,2,4,5]:[0,1,2,3,4,5];
 const code=edges.map(i=>table.find(({r})=>r.length===1&&r[0]===i).v);
 if(table.some(({r})=>!r.some(i=>edges.includes(i))))throw Error('uncovered');
 return {M,edges,code,project:table.map(({v,r})=>[v,edges.find(i=>r.includes(i))])};});
const result={graph:'Paley(17)',allSubsets:good.length,monochromaticTriangles:tris.length,triangleFree:good.reduce((s,x)=>s+x,0),maximal:maximal.length,affineGroup:272,orbits:reps.map((core,i)=>({core,size:orbits[i].size})),emptyGraphQuotients:certificates};

console.log(JSON.stringify(result,null,2));
