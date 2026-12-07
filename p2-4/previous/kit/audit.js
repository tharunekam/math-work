'use strict';module.exports=(function angular47(){
function make(bundle,data,split,fusion){const mod=s=>{const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;};const I={mod};const z={...bundle,base:mod(bundle.main).open(bundle.raw)},M=mod(data.model).prepare(I,z,data.scope,data.components,data.moment,{negative:data.phys.negative,groups:data.phys.groups.concat(data.pairs.groups)},split,fusion,data.patch),B=mod(data.branch);
 function group(i){const [p,j]=data.groups[i];globalThis.prefix47=p.join('/');const out={prefix:p,...B.bin(M,j,data.pairs.ranges.find(x=>x.prefix.join()===p.join()))};if(JSON.stringify(out)!==JSON.stringify(data.expected[i]))throw Error('original angular result changed');for(const c of out.cells)if(!c.disjoint&&c.pass!==(BigInt(c.price)*100000n>1193443547836n))throw Error('endpoint');return out;}
 return {group};}
return {make};})();
