"use strict";
const {integerRoot,smooth}=require("./semiprime.cjs");
const marks=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
function binarySearch(s,x){let a=0,b=s.length;while(a<b){const m=(a+b)>>1;if(s[m]<x)a=m+1;else b=m;}return a;}
function maskProducts(tips,slope,offset,free,where){
  const z=tips.map(v=>Number(BigInt(v)%1024n)),out=new Set();
  // Reduce each coefficient before multiplying two numeric residues.
  const star=free===null?1:(free-1)%1024, q=(slope-offset)%1024;
  function go(i,d,e,m){
    if(i===z.length){if(e%64===1&&(q*d+e)%1024===2)out.add(m);return;}
    go(i+1,d,e,m);go(i+1,d*z[i]%1024,e,m|1<<i);go(i+1,d,e*z[i]%1024,m|1<<i);
  }
  go(0,where==="first"?star:1,where==="second"?star:1,0);
  return [...out].map(m=>tips.reduce((v,p,i)=>m&(1<<i)?v*BigInt(p):v,1n));
}
function fixedPolynomial(tips,slope,offset,free,where,low,high,base,cache){
  const n=(BigInt(base)**64n+1n)/2n,L=(1n<<66n)-1n,U=n*(L+1n)**2n/(L**2n);
  const a=BigInt(slope),c=BigInt(offset),u=BigInt(free??0);
  const use=where!=="none";if(use&&!u)throw Error("unknown free affine factor");
  const polynomial=r=>(a*r-c)*(use?u*r-1n:1n);
  const smooths=cache || smooth(U/(4n*polynomial(low)));
  const masks=maskProducts(tips,slope,offset,free,where),kept=[];
  let intervals=0,isolated=0,progression=0;
  for(const ell of masks){
    let left=polynomial(low),right=polynomial(high);
    const co=4n*ell;
    for(let t=0;co*left<=U;t++,left*=low,right*=high){
      const i=binarySearch(smooths,n/(co*right)+1n),end=binarySearch(smooths,U/(co*left)+1n);
      ++intervals;
      for(let j=i;j<end;j++){
        ++isolated;
        const k=co*smooths[j],artificial=k*a*(use?u:1n);
        const x=integerRoot(n/artificial,t+1+(use?1:0))+1n,lo=x>low?x:low;
        for(let r=lo+(13313n-lo%39936n+39936n)%39936n;r<=high;r+=39936n){
          const value=k*polynomial(r)*r**BigInt(t);
          if(value>U)break;
          if(value<=n)continue;
          ++progression;
          if(C%r===0n)kept.push({r:String(r),t,ell:String(ell),mark:String(smooths[j])});
        }
      }
    }
  }
  return {base,slope,offset,free,where,masks:masks.length,intervals,isolated,progression,kept};
}
function invOdd(n,M){let x=1n;for(let i=0;i<8;i++)x=x*(2n-n*x)%M;return (x+M)%M;}
function variablePolynomial(tips,slope,offset,free,use,low,high){
  const M=1n<<128n,a=BigInt(slope),c=BigInt(offset),u=BigInt(free??0),out=[];
  if(use&&(slope===free||offset!==1))throw Error("quadratic branch must concern distinct direct roots");
  const tipsInv=[1n];
  for(const p of tips){const v=invOdd(BigInt(p),M);if(v*BigInt(p)%M!==1n)throw Error("bad inverse");
    for(const x of [...tipsInv])tipsInv.push(x*v%M);}
  const p1=(a-c)*(u-1n),der=2n*a*u-a-u*c;
  let v=0n,unit=der;
  if(use){while(!(unit&1n)){v++;unit>>=1n;}}
  const scale=1n<<(10n+v),mod=M/scale,quad=use?(1024n*a*u)>>v:0n;
  for(const [i,base] of marks.slice(2).entries()){
    let k=0,K=(base+3n)/4n%M,visited=0,lifted=0,progression=0;const kept=[];
    while(true){
      if(k>128)throw Error("orbit did not stabilize");
      if(k>=[3,8][i])for(const s of tipsInv)for(const t of [K*s%M,(M-K*s%M)%M]){
        ++visited;let r;
        if(!use){
          if((t+c)%a)continue;
          r=(t+c)/a;
        }else{
          if((t-p1)%scale)continue;
          ++lifted;
          const target=(t-p1)/scale;
          let x=0n;
          for(let j=0;j<8;j++)x=(x-(quad*x*x+unit*x-target)*invOdd(2n*quad*x+unit,mod))%mod;
          x=(x+mod)%mod;
          if((quad*x*x+unit*x-target)%mod)throw Error("invalid Hensel lift");
          r=1n+1024n*x;
          if((a*r-c)*(u*r-1n)%M!==t)throw Error("quadratic lift has wrong target");
        }
        if(r<low||r>high||r%39936n!==13313n)continue;
        ++progression;
        if(C%r===0n)kept.push({r:String(r),k});
      }
      if(K===1n)break;
      K=((4n*K*K-6n*K+3n)%M+M)%M;k++;
    }
    out.push({base:String(base),slope,offset,free,use,stabilized:k,visited,lifted,progression,kept});
  }
  return out;
}
module.exports={maskProducts,fixedPolynomial,variablePolynomial};
