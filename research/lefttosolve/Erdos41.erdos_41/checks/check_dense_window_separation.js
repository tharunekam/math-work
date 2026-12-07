"use strict";
// All geometry uses arbitrary-precision integers. An interval is a pair [left,right].
const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
function merge(intervals) {
  const out=[];
  for(const [l,r] of intervals){
    if(l>r)continue;
    const last=out.at(-1);
    if(last && l<=last[1]+1n)last[1]=max(last[1],r);
    else out.push([l,r]);
  }
  return out;
}
function windows(a,h,m) {
  if(h<1n || !Number.isInteger(m) || m<2) throw new Error('invalid radius or population');
  const raw=[];
  // Both endpoints are increasing with i, so merge needs no extra sort.
  for(let i=0;i+m<=a.length;i++)raw.push([a[i+m-1]-h,a[i]+h]);
  const good=merge(raw), extent=merge(good.map(([l,r])=>[l-h,r+h]));
  const centers=[];
  for(const [l,r] of good){
    let next=centers.length?max(l,centers.at(-1)+2n*h+1n):l;
    while(next<=r){centers.push(next);next+=2n*h+1n;}
  }
  return {h,m,good,extent,centers};
}
function overlap(a,b) {
  let i=0,j=0;
  while(i<a.length && j<b.length){
    if(max(a[i][0],b[j][0])<=min(a[i][1],b[j][1]))return true;
    if(a[i][1]<b[j][1])i++; else j++;
  }
  return false;
}
function capture(a,tests) {
  if(a.some((x,i)=>i>0 && a[i-1]>=x))throw new Error('sites must increase strictly');
  const keep=[], witnesses=[];
  let previous=0n;
  for(const [h,m] of tests){
    if(h<=previous)throw new Error('radii must increase strictly');
    previous=h;
    const w=windows(a,h,m);
    if(!w.good.length)return {missing:String(h)};
    const k=BigInt(w.centers.length),n=BigInt(m);
    if((k-1n)*n*n*(n-1n)>2n*(4n*h+1n))throw new Error('B3 difference packing bound failed');
    const earlier=keep.find(v=>overlap(v.extent,w.extent));
    if(!earlier)keep.push(w);
    const block=earlier||w;
    const center=block.centers.find(z=>a.filter(x=>x>=z-5n*h && x<=z+5n*h).length>=m);
    if(center===undefined)throw new Error('expanded cover failed');
    witnesses.push({radius:String(h),population:m,coveredFrom:String(block.h),center:String(center)});
  }
  return {kept:keep.map(w=>String(w.h)),netSizes:keep.map(w=>w.centers.length),witnesses};
}
function b3(a) {
  const sums=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    const s=a[i]+a[j]+a[k]; if(sums.has(s))return false; sums.add(s);
  }
  return true;
}
function run(){
  const small=[0n,1n,4n,16n],remote=[0n,1n,10000n,10012n,10048n];
  const cases=[['same location',small,[[4n,2],[10n,3],[20n,3]]],
               ['moving locations',remote,[[4n,2],[27n,3]]]];
  for(const p of [13,23,31]){
    const r=3*p, a=Array.from({length:p},(_,i)=>BigInt(i+r*(i*i%p)+r*r*(i*i*i%p))).sort((u,v)=>u<v?-1:1);
    const tests=[];
    for(let h=32;h<=2*Number(a.at(-1));h*=2) {
      const m=Math.max(2,Math.ceil(Math.cbrt(h)/5));
      if(windows(a,BigInt(h),m).good.length)tests.push([BigInt(h),m]);
    }
    cases.push(['moment '+p,a,tests]);
  }
  const results=cases.map(([name,a,tests])=>{
    if(!b3(a))throw new Error('invalid parent');
    return {name,count:a.length,...capture(a,tests)};
  });
  if(results[0].kept.length!==1||results[1].kept.length!==2)throw new Error('branch coverage');
  return results;
}
if(typeof module!=='undefined')module.exports={windows,capture};
if(typeof module==="undefined" || require.main===module)console.log(JSON.stringify(run(),null,2));
