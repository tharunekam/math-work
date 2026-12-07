'use strict';
// Run with node verify_persistent_guard_cuts.js
function must(ok,msg){if(!ok)throw Error(msg);}
function diffs(xs){const d=new Set();for(const x of xs)for(const y of xs)if(x>y)d.add(x-y);return d;}
function isB3(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)
  for(let k=j;k<a.length;k++){const t=a[i]+a[j]+a[k];if(s.has(t))return false;s.add(t);}return true;}
let parents=0,cliques=0;
function auditDictionary(A){
  const D=diffs(A),cand=[...D].sort((u,v)=>u-v),Q=[0];
  function extend(start){
    const framed=[1,-1].some(s=>A.some(v=>Q.every(q=>A.includes(v+s*q))));
    must(framed,'clique failed single signed chart');cliques++;
    for(let i=start;i<cand.length;i++)if(Q.every(q=>D.has(cand[i]-q))){
      Q.push(cand[i]);extend(i+1);Q.pop();
    }
  }
  extend(0);parents++;
}
function enumerate(A,start){
  auditDictionary(A);
  for(let z=start;z<=25;z++){const next=[...A,z];if(isB3(next))enumerate(next,z+1);}
}
enumerate([0],1);
const F=[0,1,4], D=diffs(F);
function targetPairs(limit){
 const pairs=[],S=[];
 for(let v=1;v<=limit;v++)if(!D.has(v)){
   const h=S.length?S[S.length-1]+5:0; pairs.push([h,h+v]);S.push(h,h+v);
 }
 if(!S.length)S.push(0);
 must([...diffs(S)].every(x=>!D.has(x)),'mixed-pattern compatibility');
 return {S,pairs};
}
const mod=(x,p)=>(x%p+p)%p;
let groups=0, plantedSites=0, checkedDeletions=0, testedSites=0;
for(const [p,limit] of [[127,3],[197,5],[251,5]]){
 const {S,pairs}=targetPairs(limit), B=64*p,L=65536*p**3, roots=new Map(),sites=[],pack=[],used=new Set();
 const cent=t=>{let z=mod(t,p);return z>(p-1)/2?z-p:z;};
 const high=t=>B*B*cent(t)+B*cent(t**3);
 for(let t=1;t<=(p-1)/2;t++){roots.set(t*t%p,t);sites.push(L+high(t)+t*t%p);}
 const avoid=[0,...D,...[...D].map(x=>-x)];
 for(let h=0;h<p;h++){
  const r=S.map(v=>mod(h+v,p));
  if(!r.every(v=>roots.has(v*((p+1)/2)%p)))continue;
  if(r.some(v=>avoid.some(d=>used.has(mod(v+d,p)))))continue;
  const row=new Map();
  for(const v of S){
    const w=4*p+h+v,y=(w%p)*((p+1)/2)%p,t=roots.get(y);
    const other=L+high(-t)+w-y,one=sites[t-1];
    must(one+other===2*L+w,'graft low-payload equality');
    sites.push(other);row.set(v,[one,other]);used.add(w%p);
  }
  pack.push(row);
 }
 must(pack.length>0 && isB3([...F,...sites]),'ordinary planted source');
 const sorted=[...sites].sort((a,b)=>a-b);
 must(sorted.slice(1).every((a,i)=>a-sorted[i]>4000*p*p),'quantitative site spacing');
 const disjoint=pack.flatMap(row=>[...row.values()].flat());
 must(new Set(disjoint).size===disjoint.length,'persistent witnesses share a site');
 const tests=[[]];
 if(pack.length>=2)for(const a of sites)tests.push([a]);
 if(pack.length>=3)for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)tests.push([sites[i],sites[j]]);
 for(const removed of tests){
   must(pack.some(row=>pairs.every(([u,v])=>{
     const four=[...row.get(u),...row.get(v)];
     return four.every(x=>!removed.includes(x)) && four[2]+four[3]-four[0]-four[1]===v-u;
   })),'one adaptive deletion hit every full guarded pattern');
   checkedDeletions++;
 }
 groups+=pack.length;plantedSites+=sites.length;testedSites+=disjoint.length;
}
// Arbitrarily interleaved physical hulls, with alternating reflections and large integral slopes.
const pow=e=>4n**BigInt(e),source=[],target=[],blocks=[];
for(let i=0;i<8;i++){
  const old=pow(20+3*i),step=pow(21+3*i),a=pow(i),d=pow(2*i+1),end=a+d*step;
  const flip=i%2===1,sign=flip?-1n:1n,t=flip?end+d*old:a-d*old;
  const image=[old,old+step].map(x=>sign*d*x+t).sort((x,y)=>x<y?-1:1);
  must(image[0]===a && image[1]===end,'signed affine image');
  source.push(old,old+step);target.push(...image);blocks.push(image);
}
must(isB3(source) && isB3(target),'true source and interleaved true target');
let cutTests=0,crossings=0;
for(let e=0;e<20;e++)for(const H of [pow(e),pow(e)+1n]){
  const count=target.filter(x=>x<=H).length;
  const cross=blocks.filter(([lo,hi])=>lo<=H&&H<hi).length;
  must(source.every(x=>x>H) && cross===count,'one point per straddling tail block');
  cutTests++;crossings+=cross;
}
let modularWindows=0, modularClasses=0;
function modularAudit(Y){
  const candidates=[[],[0],[0,1,4],[0,2,9]], DY=diffs(Y);
  for(const base of candidates){
    const old=diffs(base);
    for(const d of [1,2,3,5,7])for(const G of [2,5,8]){
      if(Array.from({length:G},(_,i)=>i+1).some(v=>DY.has(d*v)&&!old.has(v)))continue;
      for(const start of Y){
        const bins=new Map();
        for(const y of Y)if(start<=y && y<=start+d*G){
          const r=y%d; if(!bins.has(r))bins.set(r,[]); bins.get(r).push((y-r)/d);
        }
        let pairs=0,total=0;
        for(const Q of bins.values()){
          pairs+=Q.length*(Q.length-1)/2;total+=Q.length;
          if(Q.length>1){
            must([1,-1].some(sign=>base.some(anchor=>Q.every(q=>base.includes(anchor+sign*(q-Q[0]))))),
              'modular fibre signed chart');
          }
          modularClasses++;
        }
        const n=base.length,limit=n*(n-1)/2;
        must(pairs<=limit && total<=d+limit && (Math.max(0,total-d))**2<=d*n*(n-1),
          'modular pair budget');
        modularWindows++;
      }
    }
  }
}
function modularParents(Y,start){
  modularAudit(Y);
  for(let z=start;z<=16;z++){const next=[...Y,z];if(isB3(next))modularParents(next,z+1);}
}
modularParents([0],1);
console.log(JSON.stringify({parents,cliques,modularWindows,modularClasses,guardCopyFamilies:groups,plantedSites,
  taggedSites:testedSites,checkedDeletions,cutTests,crossings}));