'use strict';
const {signedSpectrumInPlace}=require('./inplace-primitive-phase-row-traversal.cjs');
const {signedSpectrum}=require('./primitive-phase-row-traversal.cjs');
const cases=[33,34,36,37,42,48,55,63,64,65,72,81,96,97,100,127,128,129,144];
function verify(cpp=null){
 if(cpp&&(cpp.length!==cases.length||cpp.some((r,i)=>r.n!==cases[i])))throw Error('physical validation input');
 return cases.map((n,i)=>{let used=0,cap=0;
  const q=signedSpectrumInPlace(n,(_d,_v,_s,h,k)=>{used=Math.max(used,h);cap=k;}),a=signedSpectrum(n);
  if(JSON.stringify(q)!==JSON.stringify(a))throw Error('two-buffer comparison '+n);
  if(cpp){const {elapsed_ms,...r}=cpp[i];if(JSON.stringify(q)!==JSON.stringify(r))throw Error('independent C++ traversal '+n);}
  if(used>cap||cap>Math.floor((Math.floor(n/2)+1)**2/4))throw Error('crossing capacity');
  return [n,q.order,q.signed.length-1,q.signed.at(-1),used,cap];
 });
}
if(require.main===module){const p=process.argv[2];const rows=p?require('fs').readFileSync(p,'utf8').trim().split('\n').map(s=>JSON.parse(s)):null;console.log(JSON.stringify(verify(rows)));}
module.exports={verify};
