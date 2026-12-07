import fs from 'node:fs';
import assert from 'node:assert/strict';
function leaveCliques(R){const n=66,T=new Uint8Array(n*n),g=(x,d)=>11*Math.floor(x/11)+(x+d)%11,pk=(a,b)=>{let l=Math.floor(a/11),m=Math.floor(b/11),x=a%11,y=b%11;if(l>m){[l,m]=[m,l];[x,y]=[y,x];}let d=(y-x+11)%11;if(l===m)d=Math.min(d,11-d);return l+6*m+36*d;},all=new Set,occupied=new Set;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)all.add(pk(a,b));for(let row of R){const a=row.map(([l,x])=>11*l+x);for(let i=0;i<6;i++)for(let j=0;j<i;j++){const k=pk(a[i],a[j]);if(occupied.has(k))throw Error('conflicting roots');occupied.add(k);}}
 const missing=[...all].filter(a=>!occupied.has(a)).sort((a,b)=>a-b),seen=new Set,covered=new Set,unrestricted=new Set,candidates=[];let physical=0;const points=Array.from({length:n},(_,i)=>i);
 let counts=Array(7).fill(0);function dfs(chosen,after){if(chosen.length===6){physical++;let k=chosen.join(',');if(seen.has(k))return;for(let d=0;d<11;d++)seen.add(chosen.map(x=>g(x,d)).sort((a,b)=>a-b).join(','));const cols=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)cols.push(pk(chosen[i],chosen[j]));for(let col of cols)unrestricted.add(col);if(new Set(cols).size===15){for(let col of cols)covered.add(col);candidates.push({row:chosen.slice(),cols});}return;}
 for(let i=0;i<=after.length-(6-chosen.length);i++){const a=after[i],next=after.slice(i+1).filter(b=>!occupied.has(pk(a,b)));dfs([...chosen,a],next);}}
 dfs([],points);let solution=null,nodes=0;function solve(rem,take){if(solution)return;nodes++;if(!rem.size){solution=take.slice();return;}let opts=null;for(let col of rem){const arr=candidates.filter(r=>r.cols.includes(col)&&r.cols.every(k=>rem.has(k)));if(opts===null||arr.length<opts.length)opts=arr;if(!arr.length)return;}for(const v of opts){const s=new Set(rem);for(const col of v.cols)s.delete(col);solve(s,[...take,v.row]);if(solution)return;}}
 if(covered.size===missing.length)solve(new Set(missing),[]);return{missing:missing.length,physical,orbitCandidates:candidates.length,uncoveredAny:missing.filter(k=>!unrestricted.has(k)),uncoveredCyclic:missing.filter(k=>!covered.has(k)),nodes,solution};}
const f=JSON.parse(fs.readFileSync(new URL('./mixed-88-planes.json',import.meta.url),'utf8'));
const got=leaveCliques(f.root_blocks);
assert.deepEqual(got,f.partial_root_census);
console.log(JSON.stringify(got));
