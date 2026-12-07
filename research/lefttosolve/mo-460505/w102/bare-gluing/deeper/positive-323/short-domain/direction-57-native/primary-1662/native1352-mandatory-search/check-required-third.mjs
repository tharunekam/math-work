import { readFileSync } from 'node:fs';
import { loadEnvironment } from './screen-required-1352.mjs';
export function makeRanker(G) {
 const {add,sub,rep,N}=G;
 const bare=new Set();for(let d=1;d<N;d++)if(G.D[d]===0)bare.add(rep[d]);
 const h=G.bank.get('7:1352');for(const [d,t] of h)if(!t)bare.add(d);
 const bank=G.nativeIds.map((ids,s)=>ids.map(id=>{
   const cells=G.bank.get(s+':'+id),shorts=cells.filter(x=>x[1]===0).map(x=>x[0]),A=new Map(cells);
   const maskConflict=cells.some(([d,t])=>G.bans.some(b=>{const n=d*N+t;return b[n>>>3]&(1<<(n&7));}));
   return {s,id,cells,shorts,A,maskConflict};
 }));
 return secondary=>{
 const a=bank[19].find(r=>r.id===secondary);if(!a)throw Error('missing mark19 signed row');
 const base=new Set([...bare,...a.shorts]);const baseList=[...base];const exclusions=new Set();
 for(let i=0;i<baseList.length;i++)for(let j=0;j<i;j++){const x=baseList[i],y=baseList[j];exclusions.add(rep[add(x,y)]);exclusions.add(rep[sub(x,y)]);}
 const fixed=new Map(h);
 function distinctCompatible(A,row){
   let common=0,hasLong=false;
   for(const [d,t]of row.cells){const prev=A.get(d);if(prev!==undefined){common++;if(prev!==t)return false;if(t!==0)hasLong=true;}}
   return common===13 || (common<=1&&!hasLong);
 }
 function compatible(row){
   if(row.maskConflict||!distinctCompatible(a.A,row)||!distinctCompatible(fixed,row))return false;
   if(row.shorts.some(d=>exclusions.has(d)))return false;
   for(let i=0;i<row.shorts.length;i++)for(let j=0;j<i;j++){const x=row.shorts[i],y=row.shorts[j];if(base.has(rep[add(x,y)])||base.has(rep[sub(x,y)]))return false;}
   return true;
 }
 const choices=[];
 for(let s=0;s<36;s++)if(s!==7&&s!==19){const ids=bank[s].filter(compatible).map(r=>r.id);choices.push({support:s,ids});}
 choices.sort((x,y)=>x.ids.length-y.ids.length||x.support-y.support);
 return {secondary,marks:choices.map(r=>[r.support,r.ids.length]),chosen:choices[0]};
 };
}
export function incompatible(G,labels) {
 const add=(x,y,sign)=>{let result=0,p=1;while(x||y){result+=p*((x%3+sign*(y%3)+3)%3);p*=3;x=Math.floor(x/3);y=Math.floor(y/3);}return result;};
 const axis=x=>Math.min(x,add(0,x,-1));
 const sets=labels.map(l=>G.bank.get(l)),allShorts=new Set();
 for(let k=1;k<G.N;k++)if(G.D[k]===0)allShorts.add(axis(k));
 for(const [i,cells] of sets.entries()){
   for(const [d,t] of cells){const n=d*G.N+t;if(!t)allShorts.add(d);
      const m=G.bans.findIndex(b=>b[n>>>3]&(1<<(n%8)));if(m!==-1)return {negative:[i,d,t,m]};}
   for(let j=0;j<i;j++){
     const overlap=cells.flatMap(([d,t])=>sets[j].some(x=>x[0]===d)?[[d,t,sets[j].find(x=>x[0]===d)[1]]]:[]);
     const clash=overlap.find(r=>r[1]!==r[2]);if(clash)return {different_values:[j,i,...clash]};
     if(overlap.length===13)continue;
     if(overlap.length>=2)return {overlap:[j,i,overlap[0][0],overlap[1][0]]};
     if(overlap.length&&overlap[0][1])return {long_intersection:[j,i,overlap[0][0],overlap[0][1]]};
   }
 }
 const S=[...allShorts];for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const x=S[i],y=S[j];for(const z of [axis(add(x,y,+1)),axis(add(x,y,-1))])if(allShorts.has(z))return {short_cap:[x,y,z]};}
 return null;
}

const [partition]=process.argv.slice(2);if(!partition)throw Error('usage: node check-required-third.mjs partition-143.json');
const G=loadEnvironment(),plan=JSON.parse(readFileSync(partition,'utf8')),rank=makeRanker(G);
let raw=0,accepted=0;for(const rec of plan.cases){
 const ranked=rank(rec.secondary);if(JSON.stringify(ranked)!==JSON.stringify(rec))throw Error('changed encoded ranking');
 const cur=G.nativeIds[rec.chosen.support];
 const trueIds=cur.filter(id=>!incompatible(G,['7:1352','19:'+rec.secondary,rec.chosen.support+':'+id]));
 if(JSON.stringify(trueIds)!==JSON.stringify(rec.chosen.ids))throw Error('independent signed geometric domain discrepancy on '+rec.secondary);
 raw+=cur.length;accepted+=trueIds.length;
}console.log(JSON.stringify({cases:plan.cases.length,raw,accepted}));
