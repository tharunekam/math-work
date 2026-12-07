'use strict';
function coverCapacity(read,cov,core,L,unconditional,conditioned,thresholds,only,observed=()=>{}) {
 const start='module.exports=injectStats(applyPhysical(module.exports,',base=JSON.parse(core.split(start)[1].split('));')[0]);
 const capRows=conditioned.map(w=>({...w,cap:w.right}));
 const text=core.replace(JSON.stringify(base),JSON.stringify({...base,[L]:[...unconditional,...capRows]}));const a='.filter(w=>le(q(w.lo,1000),vmin)',b=".filter(w=>(!w.scaleDelta||le(deltaSq,q(w.scaleDelta,1000000000)))&&(!w.cap||(globalThis.rawLimit!==null&&globalThis.rawLimit<=w.cap))&&le(q(w.lo,1000),vmin)";if(text.split(a).length!==2)throw Error('certificate gate');
 const m=cov(read,text.replace(a,b),L),goal=1193333115437n,pass=u=>BigInt(u)*100000n>goal;
 function bounded(v,limit,floor){globalThis.rawLimit=limit;return m.eval([v[0],v[1],Math.max(v[2],floor),v[3]]);}
 function test(v){const base=bounded(v,null,v[2]);if(base[4])return {v,base,lower:base[2],ok:true};
 const branches=[];let floor=v[2];for(const cap of thresholds.filter(x=>x>v[2])){const z=bounded(v,cap,floor);branches.push({floor,cap,out:z});floor=cap;}const last=bounded(v,null,floor);branches.push({floor,cap:null,out:last});
 const lower=Math.max(base[2],Math.min(...branches.map(s=>s.out[2])));return {v,base,branches,lower,ok:pass(lower)};}
 const groups=[],remaining=[];let passed=0,failed=0,minimum=Infinity;let cursor=0;
 function consume(t){const a=t.v[0],b=t.v[1];if(!only&&cursor!==a)throw Error('gap in atlas');if(b<=a)throw Error('empty interval');cursor=b;if(t.ok){passed++;minimum=Math.min(minimum,t.lower);}else{failed++;if(remaining.length&&remaining.at(-1)[1]===a)remaining.at(-1)[1]=b;else remaining.push([a,b]);}}
 for(const [i,g]of m.entries.entries()){if(only){const fine=g.cuts.filter(c=>only.some(([a,b])=>a<=c[0]&&c[1]<=b));if(!fine.length)continue;const cells=fine.map(test);cells.forEach(consume);groups.push({i,cells});observed({i,passed,failed,minimum,remaining});continue;}
 const coarse=test(g.row),cells=coarse.ok?[coarse]:g.cuts.map(test);cells.forEach(consume);groups.push({i,coarse,cells});observed({i,passed,failed,minimum,remaining});}
 if(!only&&cursor!==m.max)throw Error('incomplete domain');return {n:49,L,thresholds,only,passed,failed,minimum,remaining,groups};
}module.exports={coverCapacity};