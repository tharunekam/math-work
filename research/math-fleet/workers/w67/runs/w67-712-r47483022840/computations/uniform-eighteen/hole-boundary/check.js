
'use strict';
const assert=require('node:assert/strict');
const {descriptors}=require('./pair.js');
const {projections}=require('./profiles.js'),{triplePass,histograms}=require('./triple.js');
const r=descriptors(),coordinate=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j)));
assert.equal(r.length,68);const a=projections(null,coordinate,null);
assert.equal(a.count,186186);assert.equal(a.out.length,69668);
const possibleHistogram=new Set;let marked=0,nonempty=0,t73=0,t74=0,t75=0;
const roots=r.filter(z=>z.g===0&&z.s>=1&&z.s<=4);
for(let i=0;i<roots.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
 const T=[roots[k],roots[j],roots[i]];if(T.reduce((z,v)=>z+v.s,0)!==6)continue;marked++;
 const t=triplePass(T);for(const h of histograms(t))possibleHistogram.add(h);nonempty+=Number(t.venns>0);
 for(const v of t.examples){if(v.A===73)t73++;else if(v.A===74)t74++;else if(v.A===75)t75++;else throw Error('unexpected arc count');}
}
assert.deepEqual([marked,nonempty,t73,t74,t75],[21,13,6,83,0]);
assert.deepEqual([...possibleHistogram].sort(),['74 1,6,1,7','74 2,3,4,6','74 3,0,7,5']);
let survivors=null;if(process.argv.includes('prices')){
 const p=[];for(let i=0;i<8;i++)for(let j=0;j<i;j++)for(const a of [-3,-2,-1,1,2,3])for(const b of [1,2,3])if(b===1||Math.abs(a)===1||b!==Math.abs(a)){const z=Array(8).fill(0);z[i]=a;z[j]=b;p.push(z);}
 let out=a.out;for(let i=0;i<p.length;i+=100)out=projections(null,p.slice(i,i+100),out).out;
 survivors=out.length;assert.equal(survivors,64127);
}
const controls=require('./controls.js')();console.log(JSON.stringify({pointTypes:r.length,profiles:a.count,coordinate:a.out.length,price:survivors,marked,nonempty,t73,t74,t75,possibleHistogram:[...possibleHistogram].sort(),controls}));
