"use strict";
function adapt(sources){
 const out={...sources},k="medium-primitive-54.js",w="return {gain,independent,headSlope";
 if(out[k].split(w).length!==2)throw Error("return signature");
 out[k]=out[k].replace(w,"return {deltaSq,maxRow,gain,independent,headSlope");
 const d="direct-primitive-54.js",v="if(refl>best){best=refl;at=\"reflection\";}";if(out[d].split(v).length!==2)throw Error("comparison");
 out[d]=out[d].replace(v,v+"const tightR=require('./reflected-cell51').bound(require('./reflected-lag51.json'),L,lo,hi,y,L<=Math.floor(.055*51*51));if(tightR>best){best=tightR;at='conditioned reflection';}");
 return out;
}module.exports={adapt};
