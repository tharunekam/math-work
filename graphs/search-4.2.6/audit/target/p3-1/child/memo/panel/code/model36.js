"use strict";
function prepare(I,z,scope,p0,mom,physical,split,fs,patch){
 const F=I.mod(fs),P=I.mod(patch),B=I.mod(split),c=JSON.parse(JSON.stringify(p0));
 F.apply(c.table,[mom]);P.assign(c.table,[{D:mom.D,lo:mom.lo,hi:mom.hi,value:-physical.negative.upper}]);
 for(const g of physical.groups){const table=c.table.filter(x=>!x.prefix47).map(x=>JSON.parse(JSON.stringify(x)));if(g.prefix.length>1){const parent=c.table.find(x=>x.prefix47===g.prefix.slice(0,-1).join("/")&&x.scaleDelta===g.D&&x.lo===g.lo&&x.hi===g.hi);if(!parent)throw Error("missing parent physical price");const i=table.findIndex(x=>x.scaleDelta===g.D&&x.lo===g.lo&&x.hi===g.hi);if(i<0)throw Error("missing scale");table[i]=JSON.parse(JSON.stringify(parent));}F.apply(table,[g]);const w=table.find(x=>x.lo===g.lo&&x.hi===g.hi&&x.scaleDelta===g.D);w.prefix47=g.prefix.join("/");w.globalLower2=Math.max(w.globalLower2||0,g.globalLower2);c.table.push(w);}
 const cut="if(table.some(w=>!Number.isSafeInteger(w.lo*1000)",m=P.model(z.f["model.js"]);if(m.split(cut).length!==2)throw Error("prefix context");
 const s=m.replace(cut,"const prefixTest='filter(w=>(!w.scaleDelta';if(changed.split(prefixTest).length!==2)throw Error('prefix filter');changed=changed.replace(prefixTest,'filter(w=>(!w.prefix47||w.prefix47===globalThis.prefix47)&&(!w.scaleDelta');"+cut);
 return B.model({...z.f,"model.js":s},z.raw,z.base,z.p,z.nat,scope,c);
}
module.exports={prepare};