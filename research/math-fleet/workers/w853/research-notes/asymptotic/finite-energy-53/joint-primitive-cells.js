"use strict";
const L=+process.argv[2],n=53,m=require("./medium-joint-primitive54"),q=m.q;
const w=require("./primitive-condition-"+L+".json").local,cal=require("./inputs-58-60.json"),natural=BigInt(require("../../arithmetic/natural-normalized-21-169.json").rows[0].order===n?require("../../arithmetic/natural-normalized-21-169.json").rows[0].normalizedUpper:require("../../arithmetic/natural-normalized-21-169.json").rows.find(r=>r.order===n).normalizedUpper);
const sh=[1700,2000,2400,2900,3500,4200,4800,5400].filter(s=>100000*L>=n*n*s).at(-1),v=require("./variance-53-53-"+sh+".json"),a=v.rows.find(z=>z.n===n),b=v.jointRows.find(z=>z.n===n);
if(a.qlo*n*n>100000*L||a.qhi*n*n<100000*L||a.unit!==1000000||a.breaks.join()!==b.breaks.join()||a.maxVariance!==b.maxVariance)throw Error("assignment domain");
const cells=[],energy=q(L,n*n),shape=q(cal.mediumShape.minimumRawOverlap,1000000000),start=Math.min(...w.failures.map(z=>z.rawMinimum)),minimum=+process.argv[3]||1250;
function visit(lo,hi,cg,jg){const v=require("./primitive-case").get(L,lo,hi);if(v.empty){cells.push([lo,hi,"empty",v.gm||0]);return;}
 let best=0,deg=0;for(const d of [11,12,10,13,14,9,8]){const r=m.cell(n,d,shape,energy,energy,q(lo,1000000),q(hi,1000000),q(cg,1000000),q(jg,1000000));
 let floor=Number(r.endpoint[0]*10000000n/r.endpoint[1]);if(floor>best){best=floor;deg=d;}if(BigInt(best)*100000n>natural)break;}
 if(BigInt(best)*100000n>natural||hi-lo<=minimum){cells.push([lo,hi,BigInt(best)*100000n>natural?"proved":"open",v.gm,best,deg,cg,jg]);return;}
 const mid=Math.floor((lo+hi)/2);visit(lo,mid,cg,jg);visit(mid,hi,cg,jg);
}
for(let j=1;j<a.breaks.length;j++){const lo=Math.max(0,start,a.breaks[j-1]*10000),hi=Math.min(a.maxVariance,a.breaks[j]*10000);if(hi>lo)visit(lo,hi,a.raw[j],b.raw[j]);}
let next=Math.max(0,start);for(const c of cells){if(c[0]!==next||c[1]<c[0])throw Error("raw cover gap");next=c[1];}if(next!==a.maxVariance)throw Error("raw endpoint");
console.log(JSON.stringify({n,L,start,max:a.maxVariance,natural:String(natural),cells,accepted:cells.every(c=>c[2]!=="open")}));

