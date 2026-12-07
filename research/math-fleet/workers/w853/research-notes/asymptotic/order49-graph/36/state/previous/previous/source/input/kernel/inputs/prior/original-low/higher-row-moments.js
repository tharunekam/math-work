"use strict";
function adapt(sources){
 const k='medium-primitive-54.js',out={...sources};let s=out[k];
 const p=s.indexOf('const sigmaInput='),end=s.indexOf('function powerSupport(t)',p),tail=s.indexOf('\n',s.indexOf('return max(down(add(a[0]',end));
 if(p<0||end<0||tail<0)throw Error('early trace lower hook');
 let early=s.slice(p,tail).replace('zconstant[t]=ap[0];zerror[t]=rem;','');
 const marker=' const c=[q(1)],p=[q(1)]';
 const vlo='function trL(k){return power(eig.low,k);}';
 const var0='return max(0,mul(sub(mx,tr),sub(tr,mn)));}';
 const fq='return min(mul(rowSquare,f2,power(eta,a+b-4)),add(mul(trU(a),trU(b)),sqrtup(mul(dv(a),dv(b)))));';
 const tail0='eig.low,traceC,add(z,varV))';
 for(const v of [marker,vlo,var0,fq,tail0])if(s.split(v).length!==2)throw Error('row profile source anchor '+v);
 const init=' const earlyTrace=(()=>{'+early+';return Array.from({length:7},(_,k)=>powerSupport(k+1));})();\n';
 s=s.replace(marker,init+marker).replace(vlo,'function trL(k){const l=power(eig.low,k);return k%2===0&&k/2<=earlyTrace.length?max(l,earlyTrace[k/2-1]):l;}')
 .replace(var0,'const affine=max(0,mul(sub(mx,tr),sub(tr,mn)));const extra=max(0,sub(mul(averageRowSquare,power(eta,2*k-4)),power(trL(k),2)));return min(affine,extra);}')
 .replace(fq,'return min(mul(averageRowSquare,power(eta,a+b-4)),min(mul(rowSquare,f2,power(eta,a+b-4)),add(mul(trU(a),trU(b)),sqrtup(mul(dv(a),dv(b))))));')
 .replace(tail0,'eig.low,traceC,add(signedOp,varV))');
 out[k]=s;return out;
}
module.exports={adapt};