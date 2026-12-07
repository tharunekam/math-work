"use strict";
function demand(v,msg){if(!v)throw Error(msg);}
function sorted(xs){return [...xs].sort((a,b)=>a-b);}
function sumset(a){const s=new Set();for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++)s.add(a[i]+a[j]);return s;}
function differenceSet(a){const s=new Set();for(const x of a)for(const y of a)if(x>y)s.add(x-y);return s;}
function b3(a){const s=new Set();for(let k=0;k<a.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
 const v=a[i]+a[j]+a[k];if(s.has(v))return false;s.add(v);
}return true;}
function exactEq(a,b){return a.size===b.size&&[...a].every(x=>b.has(x));}
function fibre(d){
  const ds=sorted(d), points=[0,...ds,...ds.map(x=>-x)],first=ds[0];
  const adjacent=(x,y)=>x===y||d.has(Math.abs(x-y));
  const second=points.find(x=>x!==0&&x!==first&&adjacent(x,first));
  demand(second!==undefined,"no native triangle");
  return sorted(points.filter(x=>adjacent(x,first)&&adjacent(x,second)));
}
function translations(c,t){
  const at=t[0],parents=new Map();
  for(const oriented of [c,c.map(x=>-x)]){
    const s=sumset(oriented);
    for(const root of s){
      const shift=at-root;
      if(shift%2!==0||!t.every(z=>s.has(z-shift)))continue;
      const a=sorted(oriented.map(x=>x+shift/2));
      parents.set(a.join(","),a);
    }
  }
  return [...parents.values()];
}
function histogram(t){
  const h=new Map();let peak=0;
  for(let j=0;j<t.length;j++)for(let i=0;i<j;i++){
    const d=t[j]-t[i],v=(h.get(d)||0)+1;h.set(d,v);if(v>peak)peak=v;
  }
  return new Set([...h].filter(e=>4*e[1]>3*peak).map(e=>e[0]));
}
function exactDecoder(){
  let parents=0;
  for(let bits=0;bits<1<<13;bits++){
    const a=Array.from({length:13},(_,i)=>i).filter(i=>bits&(1<<i));
    if(a.length<3||!b3(a))continue;
    const d=differenceSet(a),c=fibre(d),s=sorted(sumset(a)),matches=translations(c,s);
    demand(matches.length===1&&matches[0].join(",")===a.join(","),"absolute full decoder");parents++;
  }
  return parents;
}
function testThin(){
  let seed=9065291;
  function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;}
  const results=[];
  for(const [q,percent,trials] of [[17,99,4],[31,96,4],[53,94,4],[73,94,3]]){
    const b=3*q, a=sorted(Array.from({length:q},(_,i)=>23+i+b*((i*i)%q)+b*b*((i*i*i)%q)));
    demand(b3(a),"ordinary moment curve");
    const d=differenceSet(a),s=sorted(sumset(a));
    let complete=0, min=Infinity,max=0;
    for(let trial=0;trial<trials;trial++){
      const t=s.filter(()=>rand()<percent/100),decoded=histogram(t);
      min=Math.min(t.length,min);max=Math.max(t.length,max);
      if(!exactEq(d,decoded))continue;
      const answers=translations(fibre(decoded),t);
      demand(answers.length===1&&answers[0].join(",")===a.join(","),"absolute thinning");
      complete++;
    }
    demand(complete>0,"no finite recovery in this sample");
    results.push({sites:q,retentionPercent:percent,observed:[min,max],trials,exactParents:complete});
  }
  return results;
}
function reflectedSharpness(){
  const result=[];
  for(let k=1;k<=5;k++){
    const off=[];let m=1n;
    for(let i=0;i<k;i++){const a=m,b=9n*m,c=81n*m;off.push(a,b,c,-a-b-c);m*=729n;}
    const t=m*2n, A=off.map(x=>t+x),B=off.map(x=>t-x);
    demand(b3(A)&&b3(B),"reflected sharp B3");
    const sb=sumset(B),common=[...sumset(A)].filter(s=>sb.has(s));
    demand(common.length===6*k,"reflected sharp bound");
    result.push({sites:4*k,overlap:common.length});
  }
  return result;
}
console.log(JSON.stringify({fullDecodings:exactDecoder(),thinnings:testThin(),sharpReflections:reflectedSharpness()},null,2));
