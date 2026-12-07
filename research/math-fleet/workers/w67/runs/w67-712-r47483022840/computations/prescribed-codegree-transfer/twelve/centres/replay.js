"use strict";
function replay(data){
 function t(n){const tri=[],pair=[],pc=m=>{let c=0;for(;m;m&=m-1)c++;return c};for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pair.push(1<<i|1<<j);for(let k=j+1;k<n;k++)tri.push(1<<i|1<<j|1<<k);}return {tri,pair,pc};}
 const a=t(9),b=t(10),floors={},six={};for(const [k,words] of [["53",data.nine53],["54",data.nine54]]){let hist={},qh=0;for(const w of words){const f=a.tri.filter((_,i)=>Boolean(BigInt(w)>>BigInt(i)&1n));if(f.length!==+k)throw Error("root ordinary degree");for(const p of a.pair){const d=f.filter(x=>(x&p)===p).length;if(d<2)throw Error("pair floor");hist[d]=(hist[d]||0)+1;}qh++;}floors[k]={representations:qh,distinct:new Set(words).size,histogram:hist};}
 let hits=0,min=50;for(const w of data.ten75){const f=b.tri.filter((_,i)=>Boolean(BigInt(w)>>BigInt(i)&1n));if(f.length!==75)throw Error("order ten size");for(let z=0;z<10;z++)for(let X=0;X<1024;X++)if(!(1<<z&X)&&b.pc(X)===5){const c=f.filter(e=>(e>>z&1)&&!(e&~(X|1<<z))).length;if(!c)throw Error("independent five");hits++;min=Math.min(min,c);}}
 let cells=0,zero=0,one=0;for(let X=0;X<512;X++)if(a.pc(X)===6){const allowed=a.pair.filter(p=>(p&X)!==p);if(allowed.length!==21)throw Error("pair budget");
  for(const missing of a.pair){const L=new Set(allowed.filter(p=>p!==missing));let best=100;
    for(const p of a.pair){const c=a.tri.filter(e=>(e&p)===p&&a.pair.some(q=>(e&q)===q&&!L.has(q))).length;best=Math.min(best,c);}
    if(best>1)throw Error("no sparse marked pair");cells++;if(best===1)one++;else zero++;
  }}
 return {ninePairFloor:floors,ten75:{types:data.ten75.length,checkedFiveSets:hits,minimumHits:min},coordinate:{cells,minimumPossibleCodegree:{zero,one}}};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(replay(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"))),null,2));
