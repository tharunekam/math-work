"use strict";
function adapt(sources){
 const out={...sources},key="medium-primitive-54.js";let s=out[key];const marker="function powerSupport(t){",raw="div(mul(a[3],le(a[3],0)?high:low),2)",adj="div(mul(ap[1],le(ap[1],0)?high:low),2)";
 for(const v of [marker,raw,adj])if(s.split(v).length!==2)throw Error("missing source marker "+v);
 const helper=`const sh=require('./schatten-lags51.json');const momentMemo=new Map();
function lagSupport(family,p){
 const key=family+':'+p;if(momentMemo.has(key))return momentMemo.get(key);
 const R=sh.families[family][p];let best=null;
 for(let j=0;j<sh.shifts.length;j++){const t=BigInt(sh.shifts[j]),v=R[j][L];if(!Number.isSafeInteger(v))throw Error("missing exact lag");
  const x=q(BigInt(v)+t*BigInt(t>=0?lower:upper)*BigInt(L),BigInt(sh.den)*BigInt(N)*BigInt(N));best=best===null?x:max(best,x);}
 momentMemo.set(key,best);return best;
}
`;
 s=s.replace(marker,helper+marker).replace(raw,"max("+raw+",lagSupport('natural-schatten-tangents',2*t-1))").replace(adj,"max("+adj+",lagSupport('natural-adjoint-schatten',2*t-1))");out[key]=s;return out;
}module.exports={adapt};
