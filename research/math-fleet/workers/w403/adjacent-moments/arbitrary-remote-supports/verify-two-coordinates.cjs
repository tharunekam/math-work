"use strict";

function twoCoordinateReplay() {
  function supports(steps) {
    let values=new Set([0]);
    for (const step of steps) {
      const next=new Set(values);
      for(const x of values)next.add(x+step);
      values=next;
    }
    return [...values].sort((a,b)=>a-b);
  }
  const shapes={uniqueExtreme:0,equalSlope:0,uniqueMinimum:0,threeAtOne:0};
  let directions=0;
  for(let p=-12;p<=12;p++)for(let q=-12;q<=12;q++){
    if(!p||!q)continue;
    directions++;
    const target=supports([p,q]), choices=target.filter(t=>t!==0);
    const lo=target[0],hi=target.at(-1);
    function check(slopes) {
      if(supports(slopes).join()!==target.join())return;
      let a=p,b=q,v=slopes.slice();
      if(a*b<0) {
        const neg=Math.min(a,b),pos=Math.max(a,b);
        const sign=pos+neg>=0?-1:1;
        if(v.filter(x=>Math.sign(x)===sign).length!==1)throw Error("opposite signs");
        shapes.uniqueExtreme++; return;
      }
      if(a<0){a=-a;b=-b;v=v.map(x=>-x);}
      if(b<a)[a,b]=[b,a];
      if(a===b) {
        if(v.length!==2||!v.every(x=>x===a))throw Error("equal slopes");
        shapes.equalSlope++;return;
      }
      if(v.filter(t=>t===a).length===1){shapes.uniqueMinimum++;return;}
      if(b!==2*a||v.length!==3||!v.every(t=>t===a))throw Error("unrecognized resonance");
      shapes.threeAtOne++;
    }
    function generate(index,slopes,positive,negative){
      if(index===choices.length){if(positive===hi&&negative===lo)check(slopes);return;}
      const t=choices[index];
      for(let count=0;;count++){
        const m=positive+Math.max(t,0)*count,n=negative+Math.min(t,0)*count;
        if(m>hi||n<lo)break;
        generate(index+1,[...slopes,...Array(count).fill(t)],m,n);
      }
    }
    generate(0,[],0,0);
  }
  let exponentTriples=0,matchedOffsets=0;
  for(let a=-12;a<=12;a++)for(let b=a+1;b<=16;b++)for(let c=b+1;c<=18;c++){
    exponentTriples++;
    const u=a,v=1+a+b;
    if(1+a+b+c!==2+u+v)continue;
    if(b!==a+1||c!==a+2)throw Error("resonance offsets");
    if(1+2**(b-a)+2**(c-a)!==7||1+2**(c-b)+2**(c-a)!==7)throw Error("mantissa");
    matchedOffsets++;
  }
  return {directions,shapes,exponentTriples,matchedOffsets};
}

process.stdout.write(JSON.stringify(twoCoordinateReplay(), null, 2)+"\n");
