// Exhaust the physical replacements after deleting at most four nonsecant blocks.
// Each candidate tracks all existing blocks sharing at least one direction pair.
// One admissible coexisting family is a clique in the pair-compatibility graph.
const fs = require("node:fs");
function partialSearch(bs, section, limit, budget=10000000) {
const S=new Set(section), fixed=bs.map(r=>r.filter(x=>S.has(x)).length===3);
const pairs=new Int16Array(67*67).fill(-1);
for(let i=0;i<bs.length;i++)for(let x of bs[i])for(let y of bs[i])if(x!==y){if(pairs[x*67+y]!==-1)throw Error('repeated pair');pairs[x*67+y]=i;}
const cand=new Map();let visited=0;
function grow(row, first, cost){
 if(++visited>budget)throw Error('neighborhood budget');
 if(row.length===6){if(cost.length===1&&bs[cost[0]].every(x=>row.includes(x)))return;
 const k=cost.slice().sort((a,b)=>a-b).join('/');if(!cand.has(k))cand.set(k,[]);cand.get(k).push(row.slice());return;}
 for(let x=first;x<=66-5+row.length;x++){
  let bad=false;const next=cost.slice();for(let y of row) {const k=pairs[x*67+y];if(k<0)continue;if(fixed[k]){bad=true;break;} if(!next.includes(k)){next.push(k);if(next.length>limit){bad=true;break;}}}
  if(!bad){row.push(x);grow(row,x+1,next);row.pop();}
 }
}
grow([],1,[]);
const empty=cand.get('')||[];
let best=bs, tested=0, searchNodes=0, upper=0;
const mutable=bs.map((r,i)=>fixed[i]?-1:i).filter(i=>i>=0);
function compatible(a,b){let n=0;for(let x of a)if(b.includes(x)&&++n>=2)return false;return true;}
function trySet(drop){
 const list=empty.slice();
 for(let t=0;t<1<<drop.length;t++){if(t===0)continue;const key=drop.filter((v,i)=>t>>i&1).join('/');list.push(...(cand.get(key)||[]));}
 if(list.length<=best.length-bs.length+drop.length)return;
 tested++;let opt=[];
 function clique(av,now){searchNodes++;if(now.length>opt.length)opt=now.slice();if(now.length+av.length<=opt.length)return;
 for(let i=0;i<av.length;i++){if(now.length+av.length-i<=opt.length)return;const r=av[i];const nx=av.slice(i+1).filter(b=>compatible(b,r));now.push(r);clique(nx,now);now.pop();}}
 clique(list,[]);const val=bs.length-drop.length+opt.length;upper=Math.max(upper,val);
 if(val>best.length){best=bs.filter((r,i)=>!drop.includes(i)).concat(opt);}
}
function subsets(pos,ds){trySet(ds);if(ds.length===limit)return;for(let i=pos;i<mutable.length;i++){ds.push(mutable[i]);subsets(i+1,ds);ds.pop();}}
subsets(0,[]);
return {best,info:{baseline:bs.length,maximum:best.length,neighborhood_deleted_at_most:limit,fixed_secants:fixed.filter(Boolean).length,partial_rows_examined:visited,qualifying_new_rows:[...cand.values()].reduce((n,x)=>n+x.length,0),searched_nontrivial_deletions:tested,clique_nodes:searchNodes}};
}
const input=JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
if (input.direction_blocks.length!==129) throw new Error("Expected the explicit 129-block witness");
const result=partialSearch(input.direction_blocks,input.section,4);
if (result.info.maximum!==129) throw new Error("Found an additional block");
console.log(JSON.stringify(result.info,null,2));
