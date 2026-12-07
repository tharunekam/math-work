function exactNumber(x){if(!Number.isSafeInteger(x))throw Error("unsafe integer intermediate");return x;}
function safeMul(a,b){return exactNumber(a*b);}
function safeAdd(a,b){return exactNumber(a+b);}
function safeSub(a,b){return exactNumber(a-b);}
function dpAdd(a,b){return a===Infinity?Infinity:safeAdd(a,b);}
"use strict";
function grayBudgetBounds(c) {
  const {grid,points,pair,higher}=c,hi=63;
  if(pair.length!==15||higher.length!==42||!grid.every(a=>Array.from(a).every(Number.isSafeInteger)))throw Error("safe six-coordinate data required");
  const vs=pair.map(s=>points[s]),digit=new Int16Array(15),step=new Int8Array(15).fill(1);
  const count=vs.reduce((n,a)=>n*a.length,1);
  if(!Number.isSafeInteger(count))throw Error("too many allocations");
  const q=[new Float64Array(64),new Float64Array(64)],changed=pair.map(e=>Array.from({length:64},(_,w)=>w).filter(w=>(w&e)===e));
  for(let h=0;h<2;h++){
    q[h][0]=1;
    for(let w=1;w<=hi;w++){
      const bit=w&-w;let a=safeMul(grid[h][bit],q[h][w^bit]);
      for(let i=0;i<15;i++){const e=pair[i];if((e&bit)&&(w&e)===e)a=safeSub(a,safeMul(vs[i][0][h],q[h][w^e]));}
      q[h][w]=a;
    }
  }
  const lows=Array(43).fill(Infinity),gains=new Float64Array(42);
  const groups=higher.filter(s=>c.supports[s].length!==3||s<(hi^s));
  function weight(v,t){return safeAdd(safeMul(v[0],q[0][t]),safeMul(v[1],q[1][t]));}
  for(let pos=0;pos<count;pos++){
    let amount=0;
    for(const s of groups){
      const t=hi^s;if(q[0][t]<0||q[1][t]<0)throw Error("negative complement");
      let one=0;
      for(const a of points[s])one=Math.max(one,weight(a,t));
      if(c.supports[s].length!==3){gains[amount++]=one;continue;}
      let two=0;
      for(const b of points[t])one=Math.max(one,weight(b,s));
      for(const a of points[s])for(const b of points[t])two=Math.max(two,safeSub(safeSub(safeAdd(weight(a,t),weight(b,s)),safeMul(a[0],b[0])),safeMul(a[1],b[1])));
      if(two>2*one)throw Error("nonconcave gain");
      gains[amount++]=one;gains[amount++]=Math.max(0,safeSub(two,one));
    }
    if(amount!==42)throw Error("support count");
    gains.sort();let value=safeAdd(q[0][hi],q[1][hi]);
    for(let k=0;k<=42;k++){if(k)value=safeSub(value,gains[42-k]);if(!Number.isSafeInteger(value))throw Error("unsafe survivor count");lows[k]=Math.min(lows[k],value);}
    if(pos+1===count)break;
    let i=0;
    while(i<15&&(digit[i]+step[i]<0||digit[i]+step[i]>=vs[i].length)){step[i]=-step[i];i++;}
    if(i===15)throw Error("short Gray path");
    const a=vs[i][digit[i]];digit[i]+=step[i];const b=vs[i][digit[i]],e=pair[i];
    for(const w of changed[i]){q[0][w]=safeSub(q[0][w],safeMul(b[0]-a[0],q[0][w^e]));q[1][w]=safeSub(q[1][w],safeMul(b[1]-a[1],q[1][w^e]));}
  }
  return {N:safeAdd(grid[0][hi],grid[1][hi]),endpoints:count,survivors:lows};
}
function independentBudget(c,k) {
 const {grid,points,pair,higher}=c,full=63,missing=42-k;
 if(k<0||k>42)throw Error("budget range");
 const vertex=pair.map(s=>points[s]),radix=new Array(15),picks=new Uint16Array(15);
 let count=1;for(let i=14;i>=0;i--){radix[i]=count;count*=vertex[i].length;}
 const incident=Array.from({length:64},(_,w)=>pair.map((s,i)=>[s,i]).filter(([s])=>(s&(w&-w))&&(w&s)===s));
 const groups=higher.filter(s=>c.supports[s].length!==3||s<(full^s));
 const Q=[new Float64Array(64),new Float64Array(64)],dp=new Float64Array(missing+1);
 let minimum=Infinity;
 for(let idx=0;idx<count;idx++){
  for(let i=0;i<15;i++)picks[i]=vertex[i].length-1-Math.floor(idx/radix[i])%vertex[i].length;
  for(let h=0;h<2;h++){Q[h][0]=1;for(let w=1;w<=63;w++){const b=w&-w;let n=safeMul(grid[h][b],Q[h][w^b]);
    for(const [e,i] of incident[w])n=safeSub(n,safeMul(vertex[i][picks[i]][h],Q[h][w^e]));Q[h][w]=n;}}
  dp.fill(Infinity);dp[0]=0;let allGain=0;
  for(const s of groups){
    const t=full^s;let one=0,two=0;
    if(c.supports[s].length===3){
      for(const a of points[s])for(const b of points[t]){
        const l=safeAdd(safeMul(a[0],Q[0][t]),safeMul(a[1],Q[1][t])),r=safeAdd(safeMul(b[0],Q[0][s]),safeMul(b[1],Q[1][s]));
        one=Math.max(one,l,r);two=Math.max(two,safeSub(safeSub(safeAdd(l,r),safeMul(a[0],b[0])),safeMul(a[1],b[1])));
      }
      const best=Math.max(one,two);
      for(let u=missing;u>0;u--)dp[u]=Math.min(dp[u],dpAdd(dp[u-1],safeSub(best,one)),u>=2?dpAdd(dp[u-2],best):Infinity);
      allGain=safeAdd(allGain,best);
    }else{
      for(const a of points[s])one=Math.max(one,safeAdd(safeMul(a[0],Q[0][t]),safeMul(a[1],Q[1][t])));
      for(let u=missing;u>0;u--)dp[u]=Math.min(dp[u],dpAdd(dp[u-1],one));
      allGain=safeAdd(allGain,one);
    }
  }
  const result=safeAdd(safeSub(safeAdd(Q[0][full],Q[1][full]),allGain),dp[missing]);if(!Number.isSafeInteger(result))throw Error("unsafe independent count");
  minimum=Math.min(minimum,result);
 }
 return {N:safeAdd(grid[0][full],grid[1][full]),endpoints:count,survive:minimum};
}

module.exports={grayBudgetBounds,independentBudget};
