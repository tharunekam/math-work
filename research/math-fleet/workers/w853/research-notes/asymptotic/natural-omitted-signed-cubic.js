"use strict";
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}
function decimal(a){a=q(a);return Number((a[0]*1000000000n+a[1]-1n)/a[1])/1e9;}

function explow(x,k){let a=q(1),b=a;for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}return b;}
function expup(x,k){const a=div(mul(power(x,k+1)),Array.from({length:k+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n));return add(explow(x,k),div(a,sub(1,div(x,k+2))));}


function factorials(limit){const f=[1n];for(let j=1;j<=limit;j++)f[j]=BigInt(j)*f[j-1];return f;}
function choose(n,k){if(k===0)return 1n;if(k>n)return 0n;let y=1n;for(let j=1;j<=k;j++)y=y*BigInt(n-k+j)/BigInt(j);return y;}
function maxq(a,b){return le(a,b)?b:a;}
function corrected_low(n,r,A,entry,stats) {
  const low=q(stats.rowLowerUnits,1000), high=q(stats.rowUpperUnits,1000);
  const traceLo=q(stats.secondTraceLowerUnits,100000), traceHi=q(stats.secondTraceUnits,100000);
  const gain=mul(n,sub(A[2+r],A[2]),q(1,2));
  const left=mul(2,low);
  const right = r===1 ? mul(2,high) : mul(6,high);
  // n times the cross-products of the complete homogeneous quadratics.
  const upperError=q(r===1?2:18,n), lowerError=q(r===1?0:18,n);
  const secondMin=sub(mul(gain,traceLo),mul(A[2+r],add(right,lowerError)));
  const secondMax=add(mul(gain,traceHi),mul(A[2+r],sub(upperError,left)));
  const zeroth=mul(n,sub(A[r],1));
  // Each n B_ij is between 1-entry and 1.
  const totalMin=add(sub(zeroth,mul(A[r+1],r*r)),secondMin);
  const totalMax=add(add(zeroth,mul(A[r+1],r*r,sub(entry,1))),secondMax);
  const shift=div(maxq(mul(-1,totalMin),totalMax),n);
  // The maximum difference of two natural stochastic entries is entry/n.
  const half=div(add(mul(A[3],entry),mul(A[4],add(div(sub(mul(3,high),low),2),q(12,n)))),n);
  return {shift,half};
}
function preciseRoot(x) {
 x=q(x);
 if(x[0]===0n)return q(0);
 const scale=10n**80n;
 const square=(x[0]*scale*scale+x[1]-1n)/x[1];
 let a=1n<<BigInt(Math.ceil(square.toString(2).length/2));
 for(;;){const b=(a+square/a)/2n;if(b>=a)break;a=b;}
 return q(a*a<square?a+1n:a,scale);
}
function corrected_cubic(n,r,A,stats) {
  const hi=q(stats.rowUpperUnits,1000),lo=q(stats.rowLowerUnits,1000),sigma=q(stats.secondTraceUnits,100000);
  const entry=q(stats.entryUnits,1000),root=sqrtup(sigma),r3=q(r===1?1:4);
  const mix=div(mul(sub(hi,lo),sqrtup(hi)),2);
  const pair=add(div(sigma,2),mul(root,hi));
  const change=add(mul(sub(A[r+3],A[3]),q(2*66,3000)),
    mul(A[r+3],add(add(mul(2,r,mix),div(mul(4,r3,hi),n)),
                     add(mul(r*r,pair),add(div(mul(6,r,r3,hi),n),div(mul(6,power(r3,2)),n*n))))));
  const half=mul(div(A[5],2),add(add(mul(2,mix),div(mul(12,hi),n)),
    add(mul(2,add(mul(entry,div(sigma,2)),mul(2,root,hi))),
    add(div(mul(3,entry,4,hi),n),add(div(mul(6,6,hi),n),q(6*6*4,n*n))))));
  return {shift:div(change,n),half:div(half,n)};
}

function dimension(n,cut,statistics){
 if(!(n>=cut+3&&cut>=4))throw Error("invalid dimensions");
 const root=sqrtup(q(statistics.secondTraceUnits,100000n)),inv=sqrtup(q(1,n)),
       entry=q(statistics.entryUnits,1000n),H=q(statistics.permanentLowerHundredths,100n);
 const A=[q(1)],c=[q(1)],f=factorials(cut+3);
 for(let k=1;k<=cut+3;k++)A[k]=mul(A[k-1],q(n,n-k+1));
 for(let k=1;k<=cut;k++){let sum=q(0);for(let j=2;j<=k;j++)sum=add(sum,mul(j===2?root:j===3?sqrtup(q(66,1000)):j===4?sqrtup(q(160,1000)):j===5?sqrtup(q(74,1000)):sqrtup(q(104,1000)),power(inv,j-2),c[k-j]));c[k]=div(sum,k);}
 // Sum all pure quadratic powers with their exact Wick norm, and majorize
 // the remaining Newton coefficients without introducing a quadratic term.
 const non=[q(1)],paired=[q(1)],traces=[q(0)];
 const sig=q(statistics.secondTraceUnits,100000),four=q(statistics.fourthTraceUpperUnits,100000);
 const op=sqrtup(sqrtup(four));
 for(let m=1;2*m<=cut;m++){
   traces[m]=m===1?sig:mul(four,power(op,2*m-4));
   let h=q(0);for(let j=1;j<=m;j++)h=add(h,mul(traces[j],paired[m-j]));
   paired[m]=div(h,2*m);
 }
 for(let k=1;k<=cut;k++){
   let sum=q(0);for(let j=3;j<=k;j++){
     const e=j===3?q(66,1000):j===4?q(160,1000):j===5?q(74,1000):q(104,1000);
     sum=add(sum,mul(sqrtup(e),power(inv,j-2),non[k-j]));
   }
   non[k]=div(sum,k);
   let all=q(0);for(let m=0;2*m<=k;m++)all=add(all,mul(preciseRoot(div(paired[m],f[2*m])),non[k-2*m]));
   if(le(all,c[k]))c[k]=all;
 }
 const cost=statistics.tagged ? require('./natural-wick-tags').buildCosts({
    cut,n,f,c,non,statistics,op,inv,paired,q,mul,le,div,preciseRoot,add,power
  }) : ((t,k)=>mul(power(inv,t),c[k-t]));
 const v=Array.from({length:4},()=>[]), diff=Array.from({length:3},()=>[]);
 for(let r=0;r<=3;r++)for(let k=0;k<=cut;k++){
   let value=q(0);for(let j=1;j<=k;j++)value=add(value,mul(choose(r+j-1,j),cost(j,k)));v[r][k]=value;
   if(statistics.tagged && r>0&&r<=2&&k>0){let d=q(0);
     for(let j=0;j<k;j++)d=add(d,mul(2,choose(r+j,j),cost(j+1,k)));diff[r][k]=d;}
 }
 function tail(r){
  const first=cut+1,aug=q(2*r*r,n),tr=add(1,aug),lambda=add(root,aug),ratio=mul(q(n,n-r),lambda);
  const decay=mul(ratio,sqrtup(q(first+1,first)));if(le(1,decay))throw Error("tail is not geometric");
  const exponent=add(q(1,2),sub(div(tr,lambda),1));
  const standard=div(mul(A[r],q(272,100),expup(exponent,20),sqrtup(first),power(ratio,first)),sub(1,decay));
  if(statistics.fourthTraceLowerUnits===undefined)return standard;
  const refined=require('./natural-minor-spectral-tail').bound({n,r,cut,A,stats:statistics,op,four,sig,q,add,sub,mul,div,power,le,sqrtup,expup});
  return refined!==undefined&&le(refined,standard)?refined:standard;
 }
 const out={order:n,cutoff:cut},baseTail=tail(0);
 for(let r=1;r<=2;r++){
  const low=corrected_low(n,r,A,entry,statistics);
   const cubic=corrected_cubic(n,r,A,statistics);
   let shift=low.shift,half=low.half,half3=q(0);const adjacent=sqrtup(div(mul(2,entry),n));
  for(let k=3;k<=cut;k++){
    const v0=v[r][k];
    const oldChange=mul(f[k],add(mul(sub(A[k+r],A[k]),power(c[k],2)),mul(A[k+r],add(mul(2,c[k],v0),power(v0,2)))));shift=add(shift,k===3 && le(cubic.shift,oldChange)?cubic.shift:oldChange);
    if(k){const coarse=mul(adjacent,add(c[k-1],v[r+1][k-1]));
      const taggedLeft=statistics.tagged ? diff[r][k] : coarse;
      const left=le(taggedLeft,coarse)?taggedLeft:coarse;
      const oldHalf=div(mul(f[k],A[k+r],add(c[k],v0),left),2);
      const part=k===3 && le(cubic.half,oldHalf)?cubic.half:oldHalf;
      if(k===3)half3=part;
      half=add(half,part);
    }
  }
  if (r===2 && statistics.site) {
   const before=corrected_low(n,2,A,entry,statistics).half;
   const previous=add(before,half3);
   const L=q(statistics.rowUpperUnits,1000), b=entry;
   const raw=statistics.site;
   if(raw.order!==n)throw Error('geometry order mismatch');
   const error3=add(div(mul(add(48,mul(12,b)),L),n),q(144,n*n));
   const sharpened=div(add(q(raw.normalizedLeadingRangeUnits,raw.units),
       add(mul(A[4],q(24,n)),mul(A[5],error3))),2*n);
   if(le(sharpened,previous))half=add(sub(half,previous),sharpened);
  }
  out["K"+r]=decimal(mul(div(n,H),add(add(shift,baseTail),tail(r))));
  if(r===2)out.halfRange2=decimal(mul(div(n,H),add(half,tail(r))));
 }
 return out;
}
function verify(first,last,cut=24,statistics={fourthTraceUpperUnits:6524,secondTraceUnits:31094,secondTraceLowerUnits:31087,entryUnits:1696,permanentLowerHundredths:117,rowLowerUnits:161,rowUpperUnits:391}){
 const rows=[],maxima={K1:0,K2:0,halfRange2:0};
 for(let n=first;n<=last;n++){const row=dimension(n,cut,statistics);rows.push(row);
   for(const k of Object.keys(maxima))maxima[k]=Math.max(maxima[k],row[k]);}
 return {first,last,cut,statistics,additionalMomentCaps:[.066,.160,.074,.104],maxima,rows};
}
module.exports={verify,dimension};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3]),Number(process.argv[4])||24),null,2));