'use strict';
const assert=require('node:assert/strict');
function run(){
  const abs=x=>x<0n?-x:x;
  let pell=[],x=3n,y=2n;
  for(let i=0;i<45;i++){
    assert.equal(x*x-2n*y*y,1n);
    if(i) assert(x>5n*pell.at(-1)[0]);
    pell.push([x,y]);[x,y]=[3n*x+4n*y,2n*x+3n*y];
  }
  const seen=new Set;
  for(let a=0;a<24;a++)for(let b=a;b<24;b++)for(let c=b;c<24;c++)for(let d=c;d<24;d++){
    const s=String(pell[a][0]+pell[b][0]+pell[c][0]+pell[d][0]);
    assert(!seen.has(s));seen.add(s);
  }
  let puiseux=0;
  for(let e=1n;e<=6n;e++)for(let t=2n;t<=25n;t++)
  for(let u=t+1n;u<=t+7n;u++)for(let v=u+1n;v<=t+10n;v++){
    const a=t**e,b=u**e,c=v**e,h=c-a;
    // Signed area after subtracting the linear term: (b-a)(1/v-1/t)-(c-a)(1/u-1/t).
    const num=abs((b-a)*u*(t-v)-(c-a)*v*(t-u));
    assert(2n*e*e*t**(2n*e+1n)*num <= (e+1n)*h**3n*t*u*v);
    puiseux++;
  }
  let conjugates=0;
  for(let a=-48n;a<=48n;a++)for(let b=-48n;b<=48n;b++){
    if(a===0n && b===0n)continue;
    assert(abs(a*a-2n*b*b)>=1n);conjugates++;
  }
  return {pellSites:pell.length,pellFourSumsOfFirst24:seen.size,lastPellX:String(pell.at(-1)[0]),puiseuxTriples:puiseux,quadraticIntegerNormChecks:conjugates};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}