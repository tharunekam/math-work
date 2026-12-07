'use strict';
const {embeddings}=require('./reflected-cross-embeddings.cjs');
function crossTranslations(A,B,b){
 const C=embeddings(A,B,b);let twos=0;
 for(const u of C)for(const v of C){
  if(u===v)continue;
  const [a,b,c,d]=u,[e,f,g,h]=v,trace=Math.abs(d*e-b*g-c*f+a*h);
  if(trace===2||trace+2>=1025)twos++;
 }
 return {twos};
}
module.exports={crossTranslations};
