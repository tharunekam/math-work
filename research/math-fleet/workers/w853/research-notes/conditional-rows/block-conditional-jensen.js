"use strict";
// Exact permanent response to omitting any two columns with two fixed omitted rows.
function twoColumnMinors(n,row1,row2) {
  if(!Number.isInteger(n)||n<2||n>10000||!(0<=row1&&row1<row2&&row2<n))throw Error("invalid row pair");
  const base=n+2,encode=(r,a,b)=>(r*base+a)*base+b;
  const one=new Map([[0,1n]]);
  function step(current,pos,row,balance,rowsLeft,colsLeft) {
    const next=new Map(),newBalance=balance+(row?1:-1),x=BigInt(pos);
    function push(r,a,b,z){
      if(z===0n||r>colsLeft||r-newBalance>rowsLeft)return;
      const key=encode(r,a,b);next.set(key,(next.get(key)||0n)+z);
    }
    for(const [key,z] of current){
      if(z===0n)continue;
      const b=key%base,tmp=(key-b)/base,a=tmp%base,r=(tmp-a)/base,c=r-balance;
      if(row){
        // Open a new row slot or use one of the previously unmatched columns.
        push(r+1,a+1,b,z);push(r+1,a,b,-x*z);
        if(b)push(r,a,b-1,BigInt(b)*x*z);
        if(c>b)push(r,a,b,BigInt(c-b)*z);
      } else {
        push(r,a,b+1,z);push(r,a,b,-x*z);
        if(a)push(r-1,a-1,b,BigInt(a)*x*z);
        if(r>a)push(r-1,a,b,BigInt(r-a)*z);
      }
    }
    return next;
  }

  // Apply the transpose of a normal row or column transition.
  function backward(w,pos,row,balance,maxR,maxC) {
    const v=new Map(),x=BigInt(pos),get=(r,a,b)=>w.get(encode(r,a,b))||0n;
    for(let r=0;r<=maxR;r++) {
      const c=r-balance;
      if(c<0||c>maxC)continue;
      for(let a=0;a<=r;a++)for(let b=0;b<=c;b++) {
        let z;
        if(row) {
          z=get(r+1,a+1,b)-x*get(r+1,a,b);
          if(b)z+=BigInt(b)*x*get(r,a,b-1);
          if(c>b)z+=BigInt(c-b)*get(r,a,b);
        } else {
          z=get(r,a,b+1)-x*get(r,a,b);
          if(a)z+=BigInt(a)*x*get(r-1,a-1,b);
          if(r>a)z+=BigInt(r-a)*get(r-1,a,b);
        }
        if(z)v.set(encode(r,a,b),z);
      }
    }
    return v;
  }

  const events=[];let rows=0,cols=0;
  for(let i=0;i<n;i++){
    if(i!==row1&&i!==row2){events.push({i,row:true,rows,cols});rows++;}
    events.push({i,row:false,rows,cols});cols++;
  }
  const N=events.length,suffix=Array(N+1);suffix[N]=one;
  for(let p=N-1;p>=0;p--){
    const e=events[p],bal=e.rows-e.cols+2;
    suffix[p]=backward(suffix[p+1],e.i,e.row,bal,Math.min(e.rows,n-e.cols),Math.min(e.cols-2,n-2-e.rows));
  }
  function advance(v,e,skipped){
    return step(v,e.i,e.row,e.rows-e.cols+skipped,n-2-e.rows-(e.row?1:0),n-e.cols-(e.row?0:1));
  }
  const C=Array.from({length:n},()=>Array(n).fill(0n));let pref=one;
  for(let first=0;first<N;first++){
    const e=events[first];
    if(!e.row){
      let gap=pref;
      for(let p=first+1;p<N;p++){
        const u=events[p];
        if(!u.row){
          let value=0n;for(const[k,z]of gap)value+=z*(suffix[p+1].get(k)||0n);
          if(value<0n)throw Error("negative minor");
          C[e.i][u.i]=C[u.i][e.i]=value;
        }
        if(p+1<N)gap=advance(gap,u,1);
      }
    }
    if(first+1<N)pref=advance(pref,e,0);
  }
  return C;
}

const units=1000000000000n,logCache=new Map();
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function logFloor(y,x) {
  if(y===x)return 0n;const g=gcd(y,x);y/=g;x/=g;
  const key=y+"/"+x;if(logCache.has(key))return logCache.get(key);
  const pos=y>x,diff=BigInt(pos?y-x:x-y),sum=BigInt(y+x),a2=diff*diff,b2=sum*sum;
  let num=diff,den=sum,result=0n;const terms=30;
  for(let j=0;j<terms;j++){
    const k=BigInt(2*j+1),t=2n*units*num,v=den*k;
    result+=pos?t/v:-(t+v-1n)/v;
    num*=a2;den*=b2;
  }
  if(!pos){
    const t=2n*units*num*b2,v=den*BigInt(2*terms+1)*(b2-a2);
    result-=(t+v-1n)/v;
  }
  logCache.set(key,result);return result;
}
function testOrder(n,adjoint) {
  const {P,C}=adjoint.allMinors(n);
  const weights=Array.from({length:n-2},(_,k)=>Array.from({length:n},(_,d)=>d===k+1?d+1:d===k+2?d-1:d));
  const logSum=weights.map(()=>0n), oneRow=weights.map(()=>0n);
  const distance=(i,j)=>Math.abs(i-j);
  let minorChecks=0,blocks=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const x=distance(i,j);if(!x)continue;
    for(let k=0;k<weights.length;k++){const y=weights[k][x];if(y!==x)oneRow[k]+=BigInt(x)*C[i][j]*logFloor(y,x);}
  }
  let spare=null;
  const pairs=[];for(let i=0;i+1<n;i+=2)pairs.push([i,i+1]);
  if(n%2)spare=n-1;
  for(const[i,j]of pairs){
    const K=twoColumnMinors(n,i,j);blocks++;
    for(let k=0;k<n;k++){
      let u=0n,v=0n;for(let l=0;l<n;l++){u+=BigInt(distance(j,l))*K[k][l];v+=BigInt(distance(i,l))*K[k][l];}
      if(u!==C[i][k]||v!==C[j][k])throw Error("minor contraction "+[n,i,j,k]);minorChecks+=2;
    }
    let total=0n;
    for(let k=0;k<n;k++)for(let l=k+1;l<n;l++){
      let s=distance(i,k),t=distance(j,l),u=distance(i,l),v=distance(j,k),x=s*t+u*v;
      if(!x)continue;
      const mass=BigInt(x)*K[k][l];total+=mass;
      for(let h=0;h<weights.length;h++){
        let w=weights[h],y=w[s]*w[t]+w[u]*w[v];
        if(y!==x)logSum[h]+=mass*logFloor(y,x);
      }
    }
    if(total!==P)throw Error("two-row mass");minorChecks++;
  }
  if(spare!==null)for(let k=0;k<n;k++){
    const x=distance(spare,k);if(!x)continue;
    for(let h=0;h<weights.length;h++){const y=weights[h][x];if(y!==x)logSum[h]+=BigInt(x)*C[spare][k]*logFloor(y,x);}
  }
  const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
  return {n,units:String(units),blocks,minorChecks,
    rows:logSum.map((s,i)=>({swap:[i+1,i+2],single:String(floor(oneRow[i],P)),paired:String(floor(s,P))}))};
}
module.exports={twoColumnMinors,logFloor,testOrder};
if(require.main===module){
  const ref=require("../../arithmetic/natural-adjoint"),out=[];
  for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)out.push(testOrder(n,ref));
  console.log(JSON.stringify(out,null,2));
}
