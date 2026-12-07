"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict');
const n=53,L=Number(process.argv[2]),rec=require('./inputs-58-60.json').records[0],original=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const row=require('./primitive-local-price-'+L+'.json'),getBounds=require('./primitive-assignment').bounds;
assert(original.n===n&&original.L===L&&row.n===n&&row.L===L&&row.profiles===4&&rec.order===n);
const [low,high]=original.spec,unit=1000000;
let source=fs.readFileSync('small-fine-probe-53.js','utf8');
function change(a,b){assert(source.split(a).length===2,a);source=source.replace(a,b);}
change('require("./gram-even-resolvent-51")','require("./gram-primitive-54")');
change('q(1724,1000),q(235,1000));','q(1724,1000),q(235,1000),module.exports.rowBound);');
change('module.exports={verify,plain,conditional,degreeCaps,specs,prepare,q,ceilMicro,floorMicro,test};','module.exports={prepare,q,le,sub,div,add,mul,power,sqrtup,ceilMicro,floorMicro,test};');
fs.writeFileSync('small-selective-'+L+'.js',source);const m=require('./small-selective-'+L),{q,sub,div,mul,power,sqrtup,le}=m;
const lowModule=require('./dense-lattice-small-low'),highModule=require('./dense-lattice-small-high');
const a=q(low,100000),b=q(high,100000),oldLo=lowModule.lowerPanel(n,...original.spec,rec),oldHi=highModule.lowerPanel(n,...original.spec,rec);
assert(oldLo.caps.join()===oldHi.caps.join()&&oldLo.caps.at(-1)===2000&&oldHi.attainable<=2000000);
const pre=new Map(),failures=[],audit=[];
function prep(lo){const v=getBounds(row,lo,2000000);if(v.empty)return null;if(!pre.has(lo)){m.rowBound=v.b2;pre.set(lo,m.prepare(a,b));}return pre.get(lo);}
for(let k=1;k<oldLo.caps.length;k++){
 const cap=oldLo.caps[k],last=oldLo.caps[k-1],raw=Math.max(0,oldHi.rawVarianceFloor[k]),cut=5000*Math.floor(raw/5000);if(raw>oldHi.attainable)continue;const p=prep(cut);
 if(!p)continue;if(k>1&&le(p.realF2,mul(a,q(last,1000))))continue;
 const h=getBounds(row,raw,2000000);if(h.empty)continue;
 const den=sub(sub(div(1,power(p.data.vmax,2)),q(235,1000)),sqrtup(div(mul(q(25593,1000),b),n)));
 assert(le(q(1,100),den));const loss=m.ceilMicro(div(h.b2,mul(den,a)));
 const row65=require("./primitive-local65-price-"+L+".json"),hh=require("./primitive-assignment65").bounds(row65,raw,2000000);if(hh.empty)continue;const fitted=Math.max(le(q(3,5),den)?h.gains[2]:-100000000,le(q(13,20),den)?hh.gains[2]:-100000000);
 const net=Math.max(oldLo.net[k],oldHi.net[k]-loss,fitted);
 const gap=m.test(a,b,net,p,last,cap).remaining;
 if(le(gap,q(1,1000000))){const need=m.ceilMicro(mul(-1,m.test(a,b,0,p,last,cap).remaining))+2;failures.push({k,cap,rawMinimum:raw,gainMinimum:need+loss,baseMinimum:need});}
 audit.push([k,raw,cut,loss,fitted,m.floorMicro(gap)]);
}
console.log(JSON.stringify({n,L,spec:original.spec,failures,audit}));
