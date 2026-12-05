function physicalRows(D,n) {
 const norm=p=>n?p.map(v=>(v%n+n)%n):p;
 function moves([a,b,c,e]){return [[b,-a,e,-c],[-b,a,-e,c],[a,a+b,c,c+e],[a,b-a,c,e-c],[-c,-e,a,b],[c,e,-a,-b],[a+c,b+e,c,e],[a-c,b-e,c,e]].map(norm);}
 let rows=[[[1,0,0,1]]],seen=new Set(['1,0,0,1']);
 for(let i=0;i<D;i++){let next=[];for(const p of rows.at(-1))for(const x of moves(p).slice(0,4)){let key=x.join(',');if(!seen.has(key)){seen.add(key);next.push(x)}}if(!next.length)break;rows.push(next);}
 return {rows,moves};
}
function flowCap(edges,P,cap,num){
 const L=edges.length,s=0,o=1,v=o+L,t=v+P,G=Array.from({length:t+1},()=>[]);
 function add(i,j,c){let a={j,r:G[j].length,c};G[i].push(a);G[j].push({j:i,r:G[i].length-1,c:0});}
 for(let i=0;i<L;i++){add(s,i+o,cap);for(const j of edges[i])add(i+o,v+j,cap);}
 for(let i=0;i<P;i++)add(v+i,t,num);
 let total=0,lev,ptr;
 function bfs(){lev=Array(t+1).fill(-1);lev[0]=0;let q=[0];for(let z=0;z<q.length;z++)for(const e of G[q[z]])if(e.c&&lev[e.j]<0){lev[e.j]=lev[q[z]]+1;q.push(e.j);}return lev[t]>=0;}
 function aug(i,f){if(i===t)return f;for(;ptr[i]<G[i].length;ptr[i]++){let e=G[i][ptr[i]];if(!e.c||lev[e.j]!==lev[i]+1)continue;let x=aug(e.j,Math.min(f,e.c));if(x){e.c-=x;G[e.j][e.r].c+=x;return x;}}return 0;}
 while(bfs()){ptr=Array(t+1).fill(0);let x;while((x=aug(s,1e15)))total+=x;}
 return {def:cap*L-total,fails:edges.map((x,i)=>lev[o+i]>=0?i:-1).filter(i=>i>=0),parents:Array.from({length:P},(_,i)=>i).filter(i=>lev[v+i]>=0)};
}
function checkPhysical(D,n){
 const {rows,moves}=physicalRows(D,n),F=[0,1];while(F.length<rows.length+3)F.push(F.at(-1)+F.at(-2));
 let out=[];
 for(let d=4;d<rows.length;d++){
 const prev=rows[d-1],idx=new Map(prev.map((p,i)=>[p.join(','),i]));
 const edges=rows[d].map(p=>[...new Set(moves(p).map(x=>idx.get(x.join(','))).filter(j=>j!==undefined))]);
 const h=flowCap(edges,prev.length,F[d+1],F[d+2]);
 out.push({d,previous:prev.length,child:edges.length,def:h.def,small:[h.fails.length,h.parents.length],witness:h.def&&h.fails.length<30?h.fails.map(i=>rows[d][i]):[]});
 }
 return out;
}
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path');
  const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'mixed-predecessor-cuts.json'),'utf8'));
  const integral=checkPhysical(16,0);
  for(const z of integral)if(!z.def||z.small[0]!==z.child-2||z.small[1]!==z.previous-2)throw Error('integral '+z.d);
  const finite=[];
  for(let n=3;n<=32;n++){const bad=checkPhysical(70,n).filter(z=>z.def);finite.push([n,bad.length,bad.map(z=>z.d),bad.at(-1)?.small||null]);}
  if(JSON.stringify(expected)!==JSON.stringify(finite))throw Error('finite cut mismatch');
  console.log('verified integral radii 4..16 and 30 complete signed groups');
}
module.exports={physicalRows,flowCap};
