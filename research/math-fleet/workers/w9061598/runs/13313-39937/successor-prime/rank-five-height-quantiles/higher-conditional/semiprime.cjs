"use strict";
function permittedProducts(tips,d){const z=tips.map(v=>Number(BigInt(v)%1024n)),labels=new Set();function rec(i,x,y,mask){if(i===z.length){if(y%64===1&&((d-1)*x+y)%1024===2)labels.add(mask);return}rec(i+1,x,y,mask);rec(i+1,x*z[i]%1024,y,mask|(1<<i));rec(i+1,x,y*z[i]%1024,mask|(1<<i))}rec(0,1,1,0);return [...labels].map(m=>tips.reduce((a,t,j)=>m&(1<<j)?a*BigInt(t):a,1n)).map(String)}

const marks=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
const residue=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function integerRoot(n,k){
  if(k===1)return n;
  const a=BigInt(k),p=a-1n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k));
  for(;;){const y=(p*x+n/(x**p))/a;if(y>=x)break;x=y;}
  if(x**a>n||(x+1n)**a<=n)throw Error("integer root not enclosed");
  return x;
}
function smooth(limit){
  const row=[];
  function visit(i,v){
    if(i===marks.length){row.push(v);return;}
    for(let x=v;x<=limit;x*=marks[i])visit(i+1,x);
  }
  visit(0,1n);
  row.sort((a,b)=>a<b?-1:1);
  return row;
}
function lowerBound(row,value){
  let lo=0,hi=row.length;
  while(lo<hi){const mid=Math.floor((lo+hi)/2);if(row[mid]<value)lo=mid+1;else hi=mid;}
  return lo;
}
function analyseFixed(tips,d,low,high,base,products=null){
  const N=(BigInt(base)**64n+1n)/2n,L=(1n<<66n)-1n,U=N*(L+1n)**2n/(L**2n),a=BigInt(d);
  if(gcd(N,residue)!==1n||marks.some(p=>gcd(N,p)!==1n))throw Error("fixed source contains repeated prime");
  const masks=permittedProducts(tips,d).map(BigInt);
  const factors=products || smooth(U/(4n*(a*low-1n)));
  const kept=[];let ranges=0,isolated=0,curve=0,progression=0;
  for(const ell of masks){
    const c=4n*ell;
    let left=a*low-1n,right=a*high-1n;
    for(let t=0;c*left<=U;t++,left*=low,right*=high){
      const start=lowerBound(factors,N/(c*right)+1n),end=lowerBound(factors,U/(c*left)+1n);
      ranges++;
      for(let j=start;j<end;j++){
        isolated++;
        const coefficient=c*factors[j],root=integerRoot(N/(coefficient*a),t+1);
        const first=root+1n>low?root+1n:low;
        for(let r=first+(13313n-first%39936n+39936n)%39936n;r<=high;r+=39936n){
          const value=coefficient*(a*r-1n)*r**BigInt(t);
          if(value>U)break;
          curve++;
          if(value<=N)continue;
          progression++;
          if(residue%r===0n)kept.push({r:String(r),t,ell:String(ell),fixed:String(factors[j])});
        }
      }
    }
  }
  return {base,d,maskProducts:masks.length,ranges,isolated,curve,progression,kept};
}

function inverseOdd(n,mod){
  let a=1n;for(let i=0;i<8;i++)a=(a*(2n-n*a))%mod;
  return (a+mod)%mod;
}
function variableResidues(tips,d,low,high){
  const M=1n<<128n,a=BigInt(d),inverses=[1n];
  for(const tip of tips){const x=inverseOdd(BigInt(tip),M);
    if(x*BigInt(tip)%M!==1n)throw Error("bad odd inverse");
    for(const old of [...inverses])inverses.push(old*x%M);
  }
  const output=[];
  for(const [i,base] of marks.slice(2).entries()){
    let k=0,K=(base+3n)/4n%M,seen=0,admissible=0;const kept=[];
    for(;;){
      if(k>128)throw Error("failed to reach fixed point");
      if(k>=[3,8][i]){
        for(const inv of inverses)for(const q of [K*inv%M,(M-K*inv%M)%M]){
          seen++;
          if((q+1n)%a)continue;
          const r=(q+1n)/a;
          if(r<low||r>high||r%39936n!==13313n)continue;
          admissible++;
          if(residue%r===0n)kept.push({k,q:String(q),r:String(r)});
        }
      }
      if(K===1n)break;
      K=((4n*K*K-6n*K+3n)%M+M)%M;k++;
    }
    output.push({base:String(base),k,seen,admissible,kept});
  }
  return output;
}
module.exports={analyseFixed,variableResidues,integerRoot,smooth,permittedProducts};
