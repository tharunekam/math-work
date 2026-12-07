"use strict";
function need(test,message){if(!test)throw Error(message);}
function pairValues(a){const set=new Set();for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++)set.add(a[i]+a[j]);return set;}
function isB3(a){const set=new Set();for(let k=0;k<a.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){const t=a[i]+a[j]+a[k];if(set.has(t))return false;set.add(t);}return true;}
const choose2=n=>n*(n-1)/2;
function audit(f,xs,del){
  const m=f.length,near=pairValues(f), good=new Set(), graph=xs.map(x=>f.filter(y=>del.has(x+y)).length);
  const gaps=new Map();
  let lost=0,total=0,fail=0;
  for(let j=1;j<m;j++)for(let i=0;i<j;i++){
    const d=f[j]-f[i];need(!gaps.has(d),"repeated gap");
    let l=0;for(const x of xs){if(del.has(f[i]+x)||del.has(f[j]+x))l++;else good.add(d+":"+x);}
    gaps.set(d,l);lost+=l;total+=xs.length;if(l*2>=xs.length)fail++;
  }
  need(lost===graph.reduce((s,k)=>s+(m-1)*k-choose2(k),0),"exact incidence count");
  need(lost<=2*(m-1)*del.size,"global loss");
  need(fail*xs.length<=4*(m-1)*del.size,"subthreshold directions");
  if(xs===f){
    let t=0,diag=0;
    for(const z of del)if(near.has(z)){t++;if(f.includes(z/2))diag++;}
    need(graph.reduce((a,b)=>a+b,0)===2*t-diag,"diagonal correction");
  }
  return {total,lost,fail};
}
function run(){
  let exhaustive=0,shifted=0,random=0,sharp=0,earlyRecords=0;
  const base=[0,1,4,13,32,71,124];
  need(isB3(base),"small parent");
  for(let n=2;n<=5;n++){
    const a=base.slice(0,n),s=[...pairValues(a)];
    for(let bits=0;bits<(1<<s.length);bits++){
      const e=new Set(s.filter((_,j)=>bits&(1<<j)));
      const r=audit(a,a,e);exhaustive++;earlyRecords+=r.total;
      if(e.size===1&&!a.includes([...e][0]/2)){need(r.lost===2*(n-1),"sharp coefficient");sharp++;}
    }
  }
  let seed=14641;
  function draw(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/2**32;}
  const large=[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722];
  need(isB3(large),"large parent");
  for(let t=0;t<256;t++){
    const n=3+Math.floor(draw()*16), a=large.slice(0,n);
    const h=2*a[n-1]+1+Math.floor(draw()*12000),left=large.filter(z=>z<=h-a[n-1]),all=pairValues(large);
    const rate=draw()*.65,e=new Set([...all].filter(z=>z<=h&&draw()<rate));
    const r=audit(a,left,e);earlyRecords+=r.total;shifted++;
    // Adding adversarial non-sums can only increase the actual observed overlap.
    const observed=new Set([...all].filter(z=>z<=h&&!e.has(z)));
    for(let j=0;j<55;j++)observed.add(Math.floor(draw()*(h+1)));
    for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){
      const d=a[j]-a[i],wanted=left.filter(x=>!e.has(x+a[i])&&!e.has(x+a[j])).length;
      let seen=0;for(const x of observed)if(observed.has(x+d))seen++;
      need(seen>=wanted,"insertions hurt absolute score");
    }
    random++;
  }
  return {exhaustiveDeletionSets:exhaustive,additionalPhysicalWindows:shifted,
    adversarialAdditionTrials:random,sharpSingleDeletions:sharp,recordsAudited:earlyRecords};
}
console.log(JSON.stringify(run(),null,2));
