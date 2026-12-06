'use strict';
// All four free rows precede the five geometric factors in the product.
// A new sign at weighted degree n enters the result with coefficient one.
function enumerate(free,horizon=145,budget=Infinity,onlyMask=null){
 if(free.some((w,i)=>!Number.isInteger(w)||w<1||w>9||(i>0&&w<=free[i-1])))throw Error("weights must be strictly increasing in 1 through 9");
 const geo=[];for(let i=1;i<=9;i++)if(!free.includes(i))geo.push(i);
 if(geo.length!==5||free.length!==4||!Number.isInteger(horizon)||horizon<1||horizon>175)throw Error('bad input');
 const size=horizon+1, unsigned=Array(size).fill(0);unsigned[0]=1;
 for(let w=1;w<=9;w++)for(let d=w;d<size;d++)unsigned[d]+=unsigned[d-w];
 if(Math.max(...unsigned)>=2**30)throw Error('insufficient integer precision');
 const counts=Array(size).fill(0),raw=Array.from({length:4},()=>new Int8Array(size));
 const part=Array.from({length:9},()=>new Int32Array(size));for(const p of part)p[0]=1;
 const choices=Array.from({length:size},(_,n)=>{
  const at=free.filter(w=>n%w===0),opts=[];
  for(let mask=0;mask<2**at.length;mask++){
   const a=free.map(w=>!at.includes(w)?0:((mask>>at.indexOf(w))&1)?-1:1);
   if(n===1&&free[0]===1&&a[0]===-1)continue;
   opts.push({a,sum:a.reduce((x,y)=>x+y,0)});
  }
  return opts;
 });
 const work=Array.from({length:size},()=>new Int32Array(9));
 let visits=0,best=0,witness=null,capped=false;
 function visit(n,pol){
  if(++visits>budget){capped=true;return;}
  const q=work[n];q[0]=0;
  for(let h=1;h<4;h++){let v=q[h-1],w=free[h],s=raw[h],b=part[h-1];
   for(let i=w;i<n;i+=w)v+=s[i]*b[n-i];q[h]=v;}
  for(let h=0;h<5;h++){const w=geo[h],j=4+h;q[j]=q[j-1]+(n>=w?pol[h]*part[j][n-w]:0);}
  const candidates=choices[n];
  for(let z=0;z<candidates.length;z++){
   const opt=candidates[z],y=q[8]+opt.sum;if(y>1||y< -1)continue;
   const a=opt.a;let d=0;
   for(let h=0;h<4;h++){raw[h][n]=a[h];d+=a[h];part[h][n]=q[h]+d;}
   for(let h=4;h<9;h++)part[h][n]=q[h]+d;
   counts[n]++;
   if(n>best){best=n;witness=Array.from({length:9},(_,k)=>{
    let w=k+1,idx=free.indexOf(w),g=pol[geo.indexOf(w)],row='';
    for(let u=w;u<=n;u+=w)row+=(idx>=0?raw[idx][u]:((u/w)%2?g:1))===1?'+':'-';return row;
   });}
   if(n<horizon)visit(n+1,pol);
   if(capped)return;
  }
 }
 for(let mask=0;mask<32;mask++){
  if(onlyMask!==null&&mask!==onlyMask)continue;
  const pol=geo.map((_,i)=>(mask>>i)&1?-1:1);
  if(geo[0]===1&&pol[0]===-1)continue;
  visit(1,pol);if(capped)break;
 }
 return {free,horizon,best,visits,capped,counts,witness};
}
module.exports={enumerate};
