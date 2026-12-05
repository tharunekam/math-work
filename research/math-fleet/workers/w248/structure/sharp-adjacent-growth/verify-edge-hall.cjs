const {physicalRows,flowCap}=require('./verify-mixed-predecessors.cjs');
function sectors(D,n,far=true,show=false){
 const {rows,moves}=physicalRows(D,n),loc=new Map();rows.forEach((row,i)=>row.forEach(x=>loc.set(x.join(','),i)));
 const norm=x=>n?x.map(v=>(v%n+n)%n):x;
 const sec=rows.map((row,d)=>row.filter(([a,b,c,e])=>(loc.get(norm([c,e,-a,-b]).join(','))??d+1)===d+1));
 const F=[0,1];while(F.length<sec.length+3)F.push(F.at(-1)+F.at(-2));let out=[];
 for(let d=3;d<sec.length;d++){
  const prev=sec[d-1],child=sec[d];if(!child.length)continue;
  const ix=new Map(prev.map((m,j)=>[m.join(','),j]));
  const edges=child.map(m=>{let[a,b,c,e]=m;let v=far?[...moves(m),norm([a,b,c+a,e+b]),norm([a,b,c-a,e-b])]:moves(m);return [...new Set(v.map(t=>ix.get(t.join(','))).filter(j=>j!==undefined))]});
  const fl=flowCap(edges,prev.length,F[d],F[d+1]),N=new Set(fl.fails.flatMap(i=>edges[i]));if(fl.def&&F[d]*fl.fails.length<=F[d+1]*N.size)throw Error('not a Hall violation');out.push({d,child:child.length,parents:prev.length,deficit:fl.def,witnessSize:fl.fails.length,neighborSize:N.size,...(show&&fl.def?{witness:fl.fails.map(i=>child[i]),neighbors:[...N].sort((a,b)=>a-b).map(i=>prev[i])}:{})});
 }
 return out;
}
const fs=require('node:fs'),path=require('node:path');
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,'near-edge-cut.json'),'utf8'));
const ball=physicalRows(8,0).rows.flat();
if(Math.max(...ball.flatMap(v=>v.map(Math.abs)))!==13)throw Error('integral radius-eight height');
const cut=sectors(8,0,false,true).find(z=>z.d===7);
if(JSON.stringify(cut.witness)!==JSON.stringify(receipt.children)||JSON.stringify(cut.neighbors)!==JSON.stringify(receipt.neighbors))throw Error('near-only witness changed');
const integral=sectors(18,0),levels=[];
if(integral.some(z=>z.deficit))throw Error('integral near-and-far transport');
for(let n=2;n<=40;n+=2){const out=sectors(70,n);if(out.some(z=>z.deficit))throw Error('signed transport '+n);levels.push([n,out.length]);}
console.log(JSON.stringify({integralRanks:integral.length,finiteLevels:levels,nearOnly:[cut.witnessSize,cut.neighborSize]}));
