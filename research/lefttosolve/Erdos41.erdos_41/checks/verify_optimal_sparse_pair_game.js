"use strict";
function ok(v,m){if(!v)throw Error(m);}
function sumset(a){const s=new Set();for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++)s.add(a[i]+a[j]);return s;}
function b3(a){const s=new Set();for(let k=0;k<a.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){const z=a[i]+a[j]+a[k];if(s.has(z))return false;s.add(z);}return true;}
function enumerate(h,k,fn){
  const a=[];
  function loop(start){
    fn(a);
    if(a.length===k)return;
    for(let j=start;j<=h;j++){a.push(j);loop(j+1);a.pop();}
  }
  loop(0);
}
function bits(x){let n=0;while(x){x&=x-1;n++;}return n;}
function fullAmbiguity(a){
  const targets=[...sumset(a)].sort((x,y)=>x-y),n=a.length,h=targets.at(-1),N=1<<targets.length;
  const other=new Uint8Array(N),masks=new Set();let checked=0,trueRows=0;
  enumerate(h,n,b=>{
    checked++;
    if(!b3(b))return;
    trueRows++;
    if(a.join(",")===b.join(","))return;
    const s=sumset(b),z=targets.reduce((t,v,i)=>s.has(v)?t|1<<i:t,0);masks.add(z);
  });
  for(const m of masks){let sub=m;while(true){other[sub]=1;if(sub===0)break;sub=(sub-1)&m;}}
  const uniqueBySampleSize=Array(targets.length+1).fill(0);
  let unobserved=0;
  for(let t=0;t<N;t++){
    if(!other[t])uniqueBySampleSize[bits(t)]++;
    const unseen=a.some(x=>a.every(y=>!(t&(1<<targets.indexOf(x+y)))));
    if(unseen){unobserved++;ok(other[t],"missed site was forced");}
  }
  ok(uniqueBySampleSize.at(-1)===1,"full reconstruction");
  return {sites:n,coordinates:a,candidateSubsets:checked,trueRows,intersectionPatterns:masks.size,
    samplingPatterns:N,isolatedPatterns:unobserved,uniqueBySampleSize};
}
function arrangement(){
  const a=[0,1,4,13],s=[...sumset(a)],c=[0,4];let total=0;
  const eq=[];
  for(const v of s){
    for(const z of c){eq.push([1,0,v-z],[0,1,v-z]);}
    eq.push([2,0,v],[0,2,v],[1,1,v]);
  }
  const keys=new Map(),patterns=new Set();
  for(let x=-30;x<=50;x++)for(let y=-30;y<=50;y++){
    const tight=eq.map(([u,v,r],i)=>u*x+v*y===r?i:-1).filter(i=>i>=0);
    const first=tight[0],second=tight.find(i=>eq[first][0]*eq[i][1]!==eq[first][1]*eq[i][0]);
    const key=[first??"-",second??"-"].join(","),set=sumset([...c,x,y]);
    const pattern=s.map(v=>set.has(v)?"1":"0").join("");
    if(keys.has(key))ok(keys.get(key)===pattern,"same affine basis gave different intersections");
    keys.set(key,pattern);patterns.add(pattern);total++;
  }
  return {latticeAssignments:total,hyperplanes:eq.length,realizedTightBases:keys.size,coveragePatterns:patterns.size};
}
function farLoss(){
  const seed=[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722];
  let tests=0;
  for(let n=8;n<=seed.length;n++){
    const a=seed.slice(0,n),s=sumset(a);
    for(let k=0;k<=n;k++){
      const base=a.slice(0,n-k), candidates=[base,base.map(x=>x+8),base.map(x=>20000-x)];
      if(k){const next=1e6+97*k;candidates.push([...base,next]);}
      candidates.push(a.map(x=>20000-x));
      for(const b of candidates){
        ok(b3(a)&&b3(b)&&b.length<=n,"bad loss input");
        const t=sumset(b),miss=a.filter(x=>!b.includes(x)).length,lost=[...s].filter(x=>!t.has(x)).length;
        ok(32*lost>=n*miss,"linear absolute distance");tests++;
      }
    }
  }
  return tests;
}
console.log(JSON.stringify({ambiguity:[fullAmbiguity([0,1,4]),fullAmbiguity([0,1,4,13])],
  arrangements:arrangement(),linearDistanceTests:farLoss()},null,2));
