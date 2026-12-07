"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict');
function change(s,from,to){assert(s.split(from).length===2,'unique marker '+from.slice(0,45));return s.replace(from,to);}
let g=fs.readFileSync('gram-even-resolvent-51.js','utf8');
g=change(g,'entry,evenOp){','entry,evenOp,additional=null){');
g=change(g,'const B2=min(power(smooth','const priorB2=min(power(smooth');
g=change(g,' const rawRow=',' const B2=additional?min(priorB2,additional):priorB2;\n const rawRow=');
fs.writeFileSync('gram-primitive-54.js',g);
let m=fs.readFileSync('medium-54-54.js','utf8');
m=change(m,'require("./gram-even-resolvent-51")','require("./gram-primitive-54")');
m=change(m,'jointGain=q(0)){const rawF=',`jointGain=q(0)){
 const L=Number(low[0]*BigInt(N*N)/low[1]);if(BigInt(L)*low[1]!==low[0]*BigInt(N*N)||low[0]*high[1]!==low[1]*high[0]||N!==54)throw Error("primitive exact energy");
 const row=require("./primitive-price-"+L+".json");if(row.n!==N||row.L!==L)throw Error("primitive price identity");
 const lower=Number(varianceLow[0]*1000000n/varianceLow[1]),upper=Number((varianceHigh[0]*1000000n+varianceHigh[1]-1n)/varianceHigh[1]);
 const result=require("./primitive-assignment").bounds(row,lower,upper),pr=result.empty?null:result;
 const rawF=`);
m=change(m,'q(1724,1000),q(235,1000));','q(1724,1000),q(235,1000),pr&&pr.b2);');
m=change(m,'const b2=add(mul(35,','const legacyB2=add(mul(35,');
m=change(m,'kappa=sub(sub(div(1,power(vmax,2)),q(235,1000)),min(rawF,','b2=pr?min(legacyB2,pr.b2):legacyB2,kappa=sub(sub(div(1,power(vmax,2)),q(235,1000)),min(rawF,');
m=change(m,'const gain=max(oldGain,sub(rawGain,div(b2,mul(kappa,low))));','const corr=pr&&le(q(3,5),kappa),gain=max(oldGain,sub(rawGain,div(b2,mul(kappa,low))),corr?q(pr.gains[0],1000000):oldGain);');
m=change(m,'const residual=add(sub(sub(baseAdj,errAdj),div(b2,kappa)),','const prior=add(sub(sub(baseAdj,errAdj),div(b2,kappa)),');
m=change(m,'check(le(0,sub(gain,q(1,256))),"capacity sign");','const residual=corr?max(prior,add(sub(baseAdj,errAdj),mul(low,sub(q(pr.gains[1],1000000),q(1,256))))):prior;check(le(0,sub(gain,q(1,256))),"capacity sign");');
fs.writeFileSync('medium-primitive-54.js',m);
const d=fs.readFileSync('energy-reflected-direct.js','utf8');
fs.writeFileSync('direct-primitive-54.js',change(d,'require("./medium-"+tag)','require("./medium-primitive-54")'));
const needle='require("./primitive-assignment").bounds(row,lower,upper)';
fs.writeFileSync('medium-joint-primitive54.js',change(m,needle,'require("./primitive-case").get(L,lower,upper)'));
