"use strict";

// Exact finite checks for pair-sum reconstruction at an origin and local interpolation.
function demand(ok,msg){if(!ok)throw Error(msg);}
function sums(a){
  const s=new Set();
  for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++)s.add(a[i]+a[j]);
  return s;
}
function b3(a){
  const s=new Set();
  for(let k=0;k<a.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
    const v=a[i]+a[j]+a[k];
    if(s.has(v))return false;
    s.add(v);
  }
  return true;
}
function same(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
function counts(a,h){return a.filter(x=>x<=h).length;}
function reconstruct(s){
  if(s.length===0)return [];
  const a=[s[0]/2], covered=new Set([s[0]]);
  for(const z of s)if(!covered.has(z)){
    const next=z-a[0];
    for(const x of a)covered.add(x+next);
    covered.add(2*next);
    a.push(next);
  }
  return a;
}
function overlap(s,d){
  let c=0;
  for(const x of s)if(s.has(x+d))c++;
  return c;
}
function originalAudits(){
  let rows=0,cutoffs=0,recordTests=0,thresholds=0,stable=0;
  function check(a){
    demand(b3(a),"true parent");rows++;
    const big=a[a.length-1],S=[...sums(a)].sort((x,y)=>x-y);
    const gaps=new Map();
    for(let j=1;j<a.length;j++)for(let i=0;i<j;i++)gaps.set(a[j]-a[i],a[j]);
    let hs;
    if(big<30)hs=Array.from({length:2*big+2},(_,i)=>i);
    else hs=[...new Set([0,...S.flatMap(x=>[x,Math.max(0,x-1)])])].sort((x,y)=>x-y);
    for(const h of hs){
      const observed=S.filter(x=>x<=h),decoded=reconstruct(observed);
      const want=observed.length?a.filter(x=>x+a[0]<=h):[];
      demand(same(decoded,want),"prefix decoding");
      cutoffs++;
    }
    if(a.length<2)return;
    for(const u of a.slice(1)){
      const h=Math.min(2*big,4*u);
      const set=new Set(S.filter(x=>x<=h)), F=counts(a,h-a[1]);
      for(let d=1;d<=h;d++){
        const v=overlap(set,d);recordTests++;
        if(gaps.has(d))demand(v===counts(a,h-gaps.get(d)),"native exact");
        else demand(3*v<=2*F+3,"nonnative partial cap");
        if(F>=13&&4*v>3*F){demand(gaps.has(d),"three-quarter false positive");thresholds++;}
        if(F>=13&&gaps.has(d)&&gaps.get(d)<=u&&5*counts(a,h-u)>=4*F){
          demand(4*v>3*F,"three-quarter miss");stable++;
        }
      }
    }
  }
  for(let m=1;m<1<<11;m++){
    const a=Array.from({length:11},(_,i)=>i).filter(i=>m&(1<<i));
    if(b3(a))check(a);
  }
  check([0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]);
  return {rows,cutoffs,recordTests,thresholds,stable};
}
function coded(t,L,G){
  const M=6n*L+G+10n;
  const c=t.map((_,i)=>M*8n**BigInt(i));
  const y=(c.length?c[c.length-1]:M)+L+2n;
  const a=t.flatMap((s,i)=>[y-c[i],y+c[i]+s]).sort((a,b)=>a<b?-1:a>b?1:0);
  demand(a.every(x=>x>=0n),"nonnegative");
  demand(b3(a),"marker B3");
  for(let i=1;i<a.length;i++)demand(a[i]-a[i-1]>G,"short gap");
  demand(a.every(x=>x<y-G||x>y+G),"near centre");
  const image=[...sums(a)].map(x=>x-2n*y).filter(x=>x>=-L&&x<=L).sort((a,b)=>a<b?-1:a>b?1:0);
  return same(t,image);
}
function translatedAudits(){
  let patterns=0,sites=0;
  for(let m=0;m<1<<11;m++){
    const t=Array.from({length:11},(_,i)=>BigInt(i-5)).filter((_,i)=>m&(1<<i));
    demand(coded(t,5n,17n),"window pattern");
    patterns++;sites+=2*t.length;
  }
  const near=[0,1,4,13,32,71];demand(b3(near),"positive local witness");
  const s=[...sums(near)].sort((a,b)=>a-b),t=s.map(x=>BigInt(x-71));
  demand(coded(t,71n,300n),"moving dense-parent spoof");
  return {patterns,sitesInterpreted:sites,denseParentSites:near.length,denseParentPairValues:s.length};
}
console.log(JSON.stringify({origin:originalAudits(),translated:translatedAudits()},null,2));
