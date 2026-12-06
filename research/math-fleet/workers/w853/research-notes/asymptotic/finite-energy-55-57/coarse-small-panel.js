"use strict";
const n=Number(process.argv[2]),first=Number(process.argv[3]),last=Number(process.argv[4]);
const m=require("./small-probe-"+n),record=require("./inputs-58-60.json").records.find(v=>v.order===n);
const out=[];
for(let L=first;L<=last;L+=2){
 const lo=Math.floor(100000*L/(n*n)),hi=Math.max(lo+1,Math.ceil(100000*L/(n*n))),p=m.prepare(m.q(lo,100000),m.q(hi,100000));
 m.specs[0]=[lo,hi,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1];
 const t=m.conditional(0,[record]);
 if(t.minimumSlackMillionths<=0)throw Error("nonstrict at "+n+","+L);
 out.push([n,L,t.minimumSlackMillionths,t.worstCell]);
}
console.log(JSON.stringify(out));
