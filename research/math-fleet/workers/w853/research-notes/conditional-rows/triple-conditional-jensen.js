"use strict";
function twoColumnMinors(n,omittedRows,omittedColumns) {
  if(!Number.isInteger(n)||n<2||n>10000||omittedRows.size!==omittedColumns.size+2)throw Error("invalid row pair");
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
    if(!omittedRows.has(i)){events.push({i,row:true,rows,cols});rows++;}
    if(!omittedColumns.has(i)){events.push({i,row:false,rows,cols});cols++;}
  }
  const N=events.length,suffix=Array(N+1);suffix[N]=one;
  for(let p=N-1;p>=0;p--){
    const e=events[p],bal=e.rows-e.cols+2;
    suffix[p]=backward(suffix[p+1],e.i,e.row,bal,Math.min(e.rows,cols-e.cols),Math.min(e.cols-2,rows-e.rows));
  }
  function advance(v,e,skipped){
    return step(v,e.i,e.row,e.rows-e.cols+skipped,rows-e.rows-(e.row?1:0),cols-e.cols-(e.row?0:1));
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


const {logFloor}=require("./block-conditional-jensen");
function three(x,y,z,a,b,c,w){
 return w[x[a]]*(w[y[b]]*w[z[c]]+w[y[c]]*w[z[b]])+
        w[x[b]]*(w[y[a]]*w[z[c]]+w[y[c]]*w[z[a]])+
        w[x[c]]*(w[y[a]]*w[z[b]]+w[y[b]]*w[z[a]]);
}
function testOrder(n,adjoint) {
 const {P,C}=adjoint.allMinors(n);
 const id=Array.from({length:n},(_,d)=>d),weights=Array.from({length:n-2},(_,k)=>id.map(d=>d===k+1?d+1:d===k+2?d-1:d));
 const logs=weights.map(()=>0n),dist=Array.from({length:n},(_,i)=>id.map(j=>Math.abs(i-j)));
 let blocks=0,minorChecks=0;
 let start=0;
 while(start+2<n){
   const rows=[start,start+1,start+2],omitted=new Set(rows),[x,y,z]=rows.map(i=>dist[i]);
   let sum=0n;
   for(let a=0;a<n-2;a++){
     const K=twoColumnMinors(n,omitted,new Set([a]));
     for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
       const old=three(x,y,z,a,b,c,id),mass=BigInt(old)*K[b][c];sum+=mass;
       if(!mass)continue;
       for(let k=0;k<weights.length;k++){
         const v=three(x,y,z,a,b,c,weights[k]);if(v!==old)logs[k]+=mass*logFloor(v,old);
       }
     }
   }
   if(sum!==P)throw Error("three-row Laplace "+[n,start]);
   minorChecks++;blocks++;start+=3;
 }
 if(start+2===n){
   const K=twoColumnMinors(n,new Set([start,start+1]),new Set());
   let total=0n;
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
     const v=[dist[start][a],dist[start+1][b],dist[start][b],dist[start+1][a]],old=v[0]*v[1]+v[2]*v[3],mass=BigInt(old)*K[a][b];
     total+=mass;if(!mass)continue;
     for(let k=0;k<weights.length;k++){const w=weights[k],y=w[v[0]]*w[v[1]]+w[v[2]]*w[v[3]];if(y!==old)logs[k]+=mass*logFloor(y,old);}
   }
   if(total!==P)throw Error("final two-row Laplace");minorChecks++;
 }else if(start+1===n)for(let a=0;a<n;a++){
   const old=dist[start][a];if(!old)continue;
   for(let k=0;k<weights.length;k++){const y=weights[k][old];if(y!==old)logs[k]+=BigInt(old)*C[start][a]*logFloor(y,old);}
 }
 const floor=a=>a>=0n?a/P:-((-a+P-1n)/P);
 return {n,blocks,minorChecks,units:"1000000000000",rows:logs.map((v,i)=>({swap:[i+1,i+2],triple:String(floor(v))}))};
}
module.exports={twoColumnMinors,testOrder};
if(require.main===module){const adjoint=require("../../arithmetic/natural-adjoint"),out=[];for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)out.push(testOrder(n,adjoint));console.log(JSON.stringify(out,null,2));}
