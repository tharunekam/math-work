'use strict';
const {setup}=require('./primary-four-transfer.cjs');
function run(type){
 if(!['path','matching'].includes(type))throw Error('invalid two-edge forest');
 const {check,T,pop}=setup(),m=type==='path'?3:4,F=m===3?[[0,1],[0,2]]:[[0,1],[2,3]],inactive=11-m;
 const bits=Array.from({length:8},(_,i)=>1<<i),patterns=[0,...bits,...bits.map((b,i)=>b|bits[(i+1)%8])];
 const old=bits.map((b,i)=>b|bits[(i+3)%8]),on=T.map(t=>old.filter(e=>(t&e)===e).reduce((v,e)=>v|e,0)),cache=new Map();
 const stats={activeProfiles:0,degreeCompatible:0,spokeMultisets:0,tenActive:0,withAllowedGraphs:0},survivors=[];
 function lists(r){const key=r.join('');if(cache.has(key))return cache.get(key);const out=[],list=[];
  function step(lo){const free=inactive-list.length,total=r.reduce((a,b)=>a+b,0);if(total>2*free||r.some(v=>v<0||v>free))return;
   if(!free){out.push(list.slice());return;}
   for(let k=lo;k<patterns.length;k++){const x=patterns[k];if(!x&&total>2*(free-1))continue;if(bits.some((b,j)=>(x&b)&&!r[j]))continue;
    for(let j=0;j<8;j++)if(x>>j&1)r[j]--;list.push(x);step(k);list.pop();for(let j=0;j<8;j++)if(x>>j&1)r[j]++;}
  }step(0);cache.set(key,out);return out;
 }
 function options(g){const v=bits[(g+4)%8],w=bits[(g+5)%8];return [0,v,w,v|w];}
 const comps=[];for(let a=0;a<=5;a++)for(let b=0;a+b<=5;b++)for(let c=0;a+b+c<=5;c++){const v=[a,b,c,5-a-b-c];comps.push([...v,...v]);}
 function profile(S){stats.activeProfiles++;const used=bits.map(b=>S.filter(x=>x&b).length);
  for(const w of comps){const r=w.map((v,j)=>v-used[j]);if(r.some(v=>v<0))continue;stats.degreeCompatible++;
   const M=bits.reduce((v,b,j)=>w[j]?v|b:v,0),target=T.map((t,j)=>1+pop((M&t)|on[j]));
   for(const I of lists(r)){stats.spokeMultisets++;if(T.some((t,j)=>I.filter(q=>!(q&t)).length!==target[j]))continue;
    stats.tenActive++;const tr=check(255,[...S,...I],F);if(tr){stats.withAllowedGraphs++;if(survivors.length<100)survivors.push({S:S.slice(),I,tr});}}
  }
 }
 for(let k=0;k<(m===3?1:8);k++){const slots=(m===3?[0,4,4]:[0,4,k,(k+4)%8]).map(options);
  function fill(s){if(s.length===m){profile(s);return;}for(const mask of slots[s.length]){s.push(mask);fill(s);s.pop();}}fill([]);}
 return {type,stats,survivors};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(process.argv[2])));
