'use strict';
const fs=require('node:fs');
function hueTrees(bank,raw){
 const d=[1,5,25,125,625,3125,15625],ids=[0,1,2,3,4,5,6],used=x=>ids.filter(i=>(x>>i)&1);
 return raw.map(({r,patterns,fresh})=>{
  const f=[0,0,0,0,0];for(const t of bank.seven[r].word)f[+t]++;
  const clauses=patterns.map(([m,tail],id)=>{const cs=Array(7).fill(-1);let x=tail;for(const i of ids)if((m>>i)&1){cs[i]=x%5;x=Math.floor(x/5);}return {m,cs,id};});
  const counts={rule:0,exception:0,split:0},all=[],allowed=new Set(fresh);
  for(let h=0;h<5;h++)for(let mask=0;mask<128;mask++){
   if(f[h]+used(mask).length<14)continue;
   const colours=[0,1,2,3,4].filter(c=>c!==h),nodes=[];
   function visit(known,code,candidates){
    let j=nodes.length;nodes.push(null);
    for(const c of candidates)if((known&c.m)===c.m){counts.rule++;nodes[j]=[-2,c.id];return j;}
    if(known===127){if(!allowed.has(code))throw Error('uncovered '+[r,code]);counts.exception++;nodes[j]=[-3,code];return j;}
    const scores=Array(7).fill(0);for(const c of candidates){let free=c.m&~known,score=4**(7-used(free).length);for(const i of used(free))scores[i]+=score;}
    let z=-1;for(const i of ids)if(!(known>>i&1)&&(z===-1||scores[i]>scores[z]))z=i;
    const hit=colours.map(c=>visit(known|1<<z,code+c*d[z],candidates.filter(rule=>rule.cs[z]===-1||rule.cs[z]===c)));
    nodes[j]=[z,...hit];counts.split++;return j;
   }
   const candidates=clauses.filter(c=>ids.every(i=>c.cs[i]===-1||((mask>>i&1)?c.cs[i]===h:c.cs[i]!==h)));
   visit(mask,used(mask).reduce((a,i)=>a+h*d[i],0),candidates);
   all.push({h,mask,nodes});
  }
  return {r,counts,all};
 });
}
module.exports=hueTrees;
if(require.main===module){
 const bank=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),data=JSON.parse(fs.readFileSync(process.argv[3],'utf8')),result=hueTrees(bank,data);
 fs.writeFileSync(process.argv[4],JSON.stringify(result));console.log(JSON.stringify(result.reduce((a,r)=>{for(const k of Object.keys(r.counts))a[k]=(a[k]||0)+r.counts[k];a.classes=(a.classes||0)+r.all.length;return a;},{})));
}
