'use strict';
const {regions,verifyRegion}=require('./verify-connected-36-regions.cjs');
const {reflected}=require('./reflected-odd-terminal.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const records=Array.from({length:11},(_,i)=>require('./connected-terminal-36-region-'+i+'.json')),rows={},classes={},stats={maxTrace:0,maxEntry:0,gcdChecks:0,withBoth:0};
 for(let i=0;i<records.length;i++){const r=records[i],x=r.result;if(r.index!==i||!eq(r.region,regions[i])||x.K!==36||x.cap!==r.region.cap||x.stats.withBoth)throw Error('region');
  if(replay&&!eq(r,verifyRegion(i)))throw Error('region replay');
  for(const [axis,q]of Object.entries(x.classes)){const t=classes[axis]||={};for(const [k,v]of Object.entries(q))t[k]=(t[k]||0)+v;}
  for(const [n,v]of Object.entries(x.rows)){if(v[3]||v[4])throw Error('marked obstruction');const t=rows[n]||=Array(5).fill(0);for(let j=0;j<5;j++)t[j]+=v[j];}
  for(const k of ['maxTrace','maxEntry'])stats[k]=Math.max(stats[k],x.stats[k]);stats.gcdChecks+=x.stats.gcdChecks;
 }
 const odd=require('./reflected-inventory-37.json').connected;if(odd.K!==37||odd.cap!==73||odd.stats.withBoth||Object.values(odd.rows).some(v=>v[3]||v[4]))throw Error('odd');
 if(replay&&!eq(odd,reflected(37)))throw Error('odd replay');
 return {even:{K:36,cap:71,rows,classes,stats},odd};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
