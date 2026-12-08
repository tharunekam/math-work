import {readFileSync} from 'node:fs';
import {localGraph,searchCapacities} from './nine-hue-bitset.mjs';
const prev=JSON.parse(readFileSync(new URL('./eighteen-nine-masks.json',import.meta.url))),base=prev.exceptional.palette,larger=prev.exceptional.attrs.map(r=>new Set(r.points)),g=localGraph('tangent'),H=[1,2,3,4,5,6],rows=[];
for(const b of [[0,1,1,2,2,2,2],[0,1,1,2,1,2,3]]){
 const U=H.filter(h=>b[h]===1),split=H.filter(h=>b[h]>1),h=H.find(h=>base.filter(x=>x%7===h).length<b[h]);
 for(let bonus=h;bonus<49;bonus+=7)if(!base.includes(bonus)){
 const all=[...base,bonus],P=[...U,...split].flatMap(h=>all.filter(x=>x%7===h).sort((a,b)=>a-b));let num=0,badCover=0,failBanks=0;const freq={};
 searchCapacities('tangent',[0,0],20,b,[P],(_,S)=>{num++;if(!larger.some(r=>S.every(v=>r.has(v))))badCover++;
 const labels=new Set();for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)labels.add(g.table[S[i]][S[j]]);
 const amb=H.filter(h=>[...labels].filter(x=>x%7===h).length<b[h]);if(amb.length>2)failBanks++;freq[amb.join()]=(freq[amb.join()]||0)+1;});
 if(num!==152||badCover||failBanks)throw Error('uncovered padded chart');rows.push({b,P,bonus,num,badCover,failBanks,freq});}}
console.log(JSON.stringify(rows,null,2));
