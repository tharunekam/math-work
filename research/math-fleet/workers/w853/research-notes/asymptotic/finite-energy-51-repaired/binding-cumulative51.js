"use strict";
function adapt(sources){
 const out={...sources},k="medium-primitive-54.js";let s=out[k];
 function rep(a,b){if(s.split(a).length!==2)throw Error("source anchor "+a.slice(0,90));s=s.replace(a,b);}
 rep("const sh=require('./schatten-lags51.json');","const sh=require('./schatten-lags51.json'),cum=require('./cumulative-lags51.json');");
 rep("const R=sh.families[family][p];","const src=family==='cumulative'?cum:sh,R=src.families[family][p];");
 rep("const dd=[q(1)];","const zfloor=[],zconstant=[],zerror=[],weight=[],dd=[q(1)];");
 rep("return max(down(add(a[0],mul(2*t,sub(raw,lowering)))),down(add(ap[0],mul(2*t,sub(first,rem)))));","zconstant[t]=ap[0];zerror[t]=rem;return max(down(add(a[0],mul(2*t,sub(raw,lowering)))),down(add(ap[0],mul(2*t,sub(first,rem)))));");
 rep("if(j===1)support2=highest;","zfloor[1]=highest;if(j===1)support2=highest;");
 rep("acc=add(acc,mul(max(power(sp,2*t),low,powerSupport(t)),dd[j-t]));","zfloor[t]=max(power(sp,2*t),low,powerSupport(t));acc=add(acc,mul(zfloor[t],dd[j-t]));");
 rep("lead=add(lead,mul(lowerFalling,dd[j]));","weight[j]=lowerFalling;lead=add(lead,mul(lowerFalling,dd[j]));");
 const a="const endpoint=max(independent,down(add(normalized,mul(floor,residual))),le(0,br)?down(mul(ex0,br)):q(0));";
 rep(a,a.replace("const endpoint","let endpoint")+ `
 let ccoef=normalized,constant=sub(0,add(div(b2,kappa),div(low,256)));
 for(let k=1;k<dd.length;k++){
  let deriv=q(0);for(let j=k;j<dd.length;j++)deriv=add(deriv,mul(weight[j],dd[j-k]));ccoef=min(ccoef,deriv);
  let anchor=zconstant[k];if(k===1)anchor=add(anchor,max(v1,reverseEnergy));
  constant=add(constant,sub(div(sub(anchor,zfloor[k]),2*k),zerror[k]));
  const joint=add(constant,lagSupport('cumulative',2*k-1)),back=add(normalized,mul(ccoef,sub(joint,x0)));
  if(le(0,back))endpoint=max(endpoint,down(mul(ex0,back)));
 }`);
 out[k]=s;return out;
}
module.exports={adapt};
