"use strict";
function adapt(sources){const out={...sources},k='direct-primitive-54.js',mark='cells.push(checkCell(l,h,Math.max(va.raw[j],v.raw[k]),Math.max(vj.raw[j],w.raw[k])));';if(out[k].split(mark).length!==2)throw Error('fine cell hook');
 out[k]=out[k].replace(mark,`const ru=Math.max(va.raw[j],v.raw[k]),ju=Math.max(vj.raw[j],w.raw[k]),cell=checkCell(l,h,ru,ju);if(cell[4]||h===l){cells.push(cell);continue;}for(let lo=l;lo<h;lo+=250){cells.push(checkCell(lo,Math.min(lo+250,h),ru,ju));}`);return out;}
module.exports={adapt};