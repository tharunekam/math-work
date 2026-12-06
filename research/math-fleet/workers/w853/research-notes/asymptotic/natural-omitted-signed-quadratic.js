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
function dimension(n,cut,statistics){
 if(!(n>=cut+3&&cut>=4))throw Error("invalid dimensions");
 const root=sqrtup(q(statistics.secondTraceUnits,100000n)),inv=sqrtup(q(1,n)),
       entry=q(statistics.entryUnits,1000n),H=q(statistics.permanentLowerHundredths,100n);
 const A=[q(1)],c=[q(1)],f=factorials(cut+3);
 for(let k=1;k<=cut+3;k++)A[k]=mul(A[k-1],q(n,n-k+1));
 for(let k=1;k<=cut;k++){let sum=q(0);for(let j=2;j<=k;j++)sum=add(sum,mul(j===2?root:j===3?sqrtup(q(66,1000)):j===4?sqrtup(q(160,1000)):j===5?sqrtup(q(74,1000)):sqrtup(q(104,1000)),power(inv,j-2),c[k-j]));c[k]=div(sum,k);}
 const v=Array.from({length:4},()=>[]);
 for(let r=0;r<=3;r++)for(let k=0;k<=cut;k++){
   let value=q(0);for(let j=1;j<=k;j++)value=add(value,mul(choose(r+j-1,j),power(inv,j),c[k-j]));v[r][k]=value;
 }
 function tail(r){
  const first=cut+1,aug=q(2*r*r,n),tr=add(1,aug),lambda=add(root,aug),ratio=mul(q(n,n-r),lambda);
  const decay=mul(ratio,sqrtup(q(first+1,first)));if(le(1,decay))throw Error("tail is not geometric");
  const exponent=add(q(1,2),sub(div(tr,lambda),1));
  return div(mul(A[r],q(272,100),expup(exponent,20),sqrtup(first),power(ratio,first)),sub(1,decay));
 }
 const out={order:n,cutoff:cut},baseTail=tail(0);
 for(let r=1;r<=2;r++){
  const low=corrected_low(n,r,A,entry,statistics);
   let shift=low.shift,half=low.half;const adjacent=sqrtup(div(mul(2,entry),n));
  for(let k=3;k<=cut;k++){
    const v0=v[r][k];
    shift=add(shift,mul(f[k],add(mul(sub(A[k+r],A[k]),power(c[k],2)),mul(A[k+r],add(mul(2,c[k],v0),power(v0,2))))));
    if(k)half=add(half,div(mul(f[k],A[k+r],add(c[k],v0),adjacent,add(c[k-1],v[r+1][k-1])),2));
  }
  out["K"+r]=decimal(mul(div(n,H),add(add(shift,baseTail),tail(r))));
  if(r===2)out.halfRange2=decimal(mul(div(n,H),add(half,tail(r))));
 }
 return out;
}
function verify(first,last,cut=24,statistics={secondTraceUnits:31094,secondTraceLowerUnits:31087,entryUnits:1696,permanentLowerHundredths:117,rowLowerUnits:161,rowUpperUnits:391}){
 const rows=[],maxima={K1:0,K2:0,halfRange2:0};
 for(let n=first;n<=last;n++){const row=dimension(n,cut,statistics);rows.push(row);
   for(const k of Object.keys(maxima))maxima[k]=Math.max(maxima[k],row[k]);}
 return {first,last,cut,statistics,additionalMomentCaps:[.066,.160,.074,.104],maxima,rows};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3]),Number(process.argv[4])||24),null,2));