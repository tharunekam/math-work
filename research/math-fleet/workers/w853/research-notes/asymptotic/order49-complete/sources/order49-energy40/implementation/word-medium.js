'use strict';
function gainFeatures(n,L,words,cap,joint) {
 if(cap.w2.join(',')!==joint.w2.join(',')||cap.w3.join(',')!==joint.w3.join(','))throw Error('variance pricing mismatch');
 const E=BigInt(L),floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y),safe=x=>{const v=Number(x);if(!Number.isSafeInteger(v)||BigInt(v)!==x)throw Error('unsafe coefficient');return v;};
 return words.map((word,k)=>{let lo=0n,hi=0n,a=0n,b=0n,energy=0n;const f=Array.from({length:n},(_,i)=>i);
  for(let t=0;t<word.length;t+=2){const d=word[t],x=word[t+1];if(!Number.isSafeInteger(d)||!Number.isSafeInteger(x)||d<1||x<1||d>=n||x>=n||f[d]!==d||d===x)throw Error('invalid moved index');f[d]=x;const D=BigInt(x-d),Q=D*D;energy+=Q;lo+=cap.w2[d]*Q;hi+=cap.w3[d]*Q;a+=2n*cap.a[d]*D;b+=2n*joint.a[d]*D;}
  if(energy!==E||new Set(f).size!==n)throw Error('nonpermutation or wrong displacement');
  return [k,safe(floor(lo,E)),safe(ceil(hi,E)),safe(floor(a,E)),safe(floor(b,E))];
 });
}
function groups(rows,varianceStep,gainStep=0) {if(!Number.isSafeInteger(varianceStep)||varianceStep<1||!Number.isSafeInteger(gainStep)||gainStep<0)throw Error('wrong grouping');
 const z=new Map();for(const [k,lo,hi,a,b] of rows){const key=[Math.floor(lo/varianceStep),...(gainStep?[Math.floor(a/gainStep),Math.floor(b/gainStep)]:[])].join(',');if(!z.has(key))z.set(key,{scope:[lo,hi,a,b],words:[]});const h=z.get(key),r=h.scope;r[0]=Math.min(r[0],lo);r[1]=Math.max(r[1],hi);r[2]=Math.min(r[2],a);r[3]=Math.min(r[3],b);h.words.push(k);}
 return [...z.values()];}
function expose(s){const h=' function direct(L,loRaw=0,refine=true){',a=s.indexOf(h),t='  for(let j=1;j<v.breaks.length;j++){const a=Math.max(loRaw',b=s.indexOf(t,a);
 if(a<0||b<0||s.indexOf(h,a+1)>=0||s.split('return {low,direct,thresholds,local};').length!==2)throw Error('original scalar interface');
 let prefix=s.slice(a,b).replace(h,' function onWords(L,rows){').replace('function cell(a,b,rg,jg){','function cell(a,b,rg,jg,phys){').replace('q(jg,1e6)),z=','q(jg,1e6),phys),z=');if(!prefix.includes('q(jg,1e6),phys)'))throw Error('physical bounds not supplied');
 const x=prefix.indexOf('{const use=L<=priced.lag.upper'),y=prefix.indexOf('if(BigInt(h)*100000n>goal)break;',x);if(x<0||y<0)throw Error('physical-only normalized endpoint');prefix=prefix.slice(0,x)+prefix.slice(y);return s.replace(h,prefix+'  return rows.map(row=>cell(...row));\n }\n'+h).replace('return {low,direct,thresholds,local};','return {low,direct,thresholds,local,onWords};');}
function open(read,L) {const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},input=k=>read('graph/kernel/inputs/'+k),core=mod(read('graph/kernel/shell49.js')).open(input),ang=mod(read('angular49.js')),curve=mod(read('curve.js')),cond=mod(read('graph/conditioned-direct.js')),degree=JSON.parse(read('angular/degree49.json'));
 const adapted=mod(read('physical.js')).bind(mod(read('moremarks.js')).bind(mod(read('tighten.js')).bind(curve.bind(ang.strengthen(core,degree))))),get=k=>k==='../../conditioned-sources.json'?read('graph/conditioned-sources.json'):k==='prior/solver.js'?expose(curve.solver(input(k))):input(k);
 const M=cond.run(adapted,get,L).one.M,K=core.eng.assemble(49,core.A,core.d),R=K.runtime({sources:K.std,data:K.data});
 return {model:M,features:words=>gainFeatures(49,L,words,R.get('energy-costs-capacity').pricesForVariance(49,L),R.get('energy-costs-joint').pricesForVariance(49,L))};
}
module.exports={gainFeatures,groups,expose,open};