"use strict";
const {integerRoot}=require("./semiprime.cjs");
const O=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
const C=(2n**3328n+1n)/((2n**256n+1n)*O[0]*O[1]);
function lower(arr,value){let a=0,b=arr.length;while(a<b){const m=(a+b)>>1;if(arr[m]<value)a=m+1;else b=m;}return a;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function cleanPrimaryForest(tips,shapes,bitsStart,bitsEnd,rootCount,otherFloor,fromP=0,toP=1000){
  if(!Number.isInteger(rootCount)||rootCount<1||rootCount>4||otherFloor<2)throw Error("invalid primary forest");
  const dyad=1n<<BigInt(rootCount);
  if(shapes.length>2 || shapes.some(([a,c])=>!(a>0&&c>0&&Number.isSafeInteger(a)&&Number.isSafeInteger(c))))throw Error("invalid shape");
  const affine=shapes.map(([a,c])=>[BigInt(a),BigInt(c)]),deg=affine.length;
  const product=r=>affine.reduce((s,[a,c])=>s*(a*r-c),1n);
  const lead=affine.reduce((v,[a])=>v*a,1n);
  if(O.some(q=>gcd(C,q)!==1n))throw Error("fixed and residual sources intersect");
  const low=1n<<BigInt(bitsStart),high=(1n<<BigInt(bitsEnd))-1n;
  const H=(1n<<75n)-1n,T=(1n<<BigInt(otherFloor))-1n,k=BigInt(rootCount-1);
  const U=C*(H+1n)*(T+1n)**k/(H*T**k);
  const q0=product(low),q1=product(high);
  const least=dyad*q0*low,coefU=U/least,ab=[];
  for(let a=1n;a<=coefU;a*=O[0])for(let v=a;v<=coefU;v*=O[1])ab.push(v);
  ab.sort((a,b)=>a<b?-1:1);
  const tipProducts=[1n];for(const q of tips)for(const v of [...tipProducts])tipProducts.push(v*BigInt(q));
  const kept=[],shards=[];let mask512=0,compatible=0;
  for(const ell of tipProducts){
    const residueQ=product(1n),Q13=product(13313n);
    if(ell*residueQ%512n!==1n)continue;
    mask512++;
    for(let f=1n,fc=0;dyad*ell*f*q0*low<=U;f*=O[2],fc++){
      if(ell*f*residueQ%6656n!==1n)continue;
      compatible++;
      for(let pp=1n,j=0;dyad*ell*f*pp*q0*low<=U;pp*=O[3],j++){
        if(j<fromP||j>=toP)continue;
        let row=shards.find(s=>s.j===j);
        if(!row){row={j,blocks:0,roots:0,inProgression:0,actualDivisors:0};shards.push(row);}
        const co=dyad*ell*f*pp;let L=q0*low,R=q1*high;
        for(let t=1;co*L<=U;t++,L*=low,R*=high){
          const i=lower(ab,C/(co*R)+1n),end=lower(ab,U/(co*L)+1n);
          row.blocks++;
          for(let k=i;k<end;k++){
            const c=co*ab[k];
            if((c*Q13*(t%2?13313n:1n)-dyad*C)%39936n)continue;
            row.roots++;
            const x=integerRoot(C/(c*lead),t+deg)+1n,lo=x>low?x:low;
            for(let r=lo+(13313n-lo%39936n+39936n)%39936n;r<=high;r+=39936n){
              const value=c*product(r)*r**BigInt(t);
              if(value>U)break;
              if(value<=C)continue;
              row.inProgression++;
              if(C%r===0n){row.actualDivisors++;kept.push({r:String(r),value:String(value),ell:String(ell),fc,j,t});}
            }
          }
        }
      }
    }
  }
  shards.sort((a,b)=>a.j-b.j);
  return {rootCount,otherFloor,shapes,bitsStart,bitsEnd,fromP,toP,tipCount:tips.length,twoMarkProducts:ab.length,mask512,compatible,shards,kept};
}
module.exports={cleanPrimaryForest};
