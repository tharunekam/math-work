"use strict";
function replay(){
  let graphs=0,triangles=0,checks=0,exactTriangles=0,paley17Triangles=0;
  function check(x,msg){checks++;if(!x)throw Error(msg);}
  function examine(A,paley17=false){
    graphs++;const n=A.length,deg=A.map(r=>r.reduce((x,y)=>x+y,0)),q=deg.map(d=>2*d-n+1),Q=q.reduce((s,x)=>s+x*x,0);
    const c=Array.from({length:n},()=>Array(n).fill(0));
    let T=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let z=0;for(let k=0;k<n;k++)if(k!==i&&k!==j&&A[i][k]===A[i][j]&&A[j][k]===A[i][j])z++;c[i][j]=c[j][i]=z;T=Math.max(T,z);}
    const s=4*T+5-n;
    let D=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D+=T-c[i][j];
    check(s>=0,"slack nonnegative");check(8*D+3*Q===n*(n-1)*s,"Goodman slack");
    let M=0,L=0,edgeCharge=0,vertexCharge=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
      const col=A[i][j];if(A[i][k]!==col||A[j][k]!==col)continue;
      M++;triangles++;const S=[i,j,k],x=Array(8).fill(0);for(let v=0;v<n;v++)if(!S.includes(v)){let mask=0;for(let z=0;z<3;z++)if(A[v][S[z]]===col)mask|=1<<z;x[mask]++;}
      const t=x[7],d12=T-c[i][j],d13=T-c[i][k],d23=T-c[j][k],ds=d12+d13+d23,qs=S.map(v=>col===1?q[v]:-q[v]),qa=qs.reduce((a,b)=>a+Math.abs(b),0);
      const ref=[T-1-t,2+t,2+t,T-1-t,2+t,T-1-t,T-1-t,t],e=x.map((a,b)=>a-ref[b]);
      check(t<=T-1,"triple cap");check(ref.every(z=>z>=0),"reference nonnegative");
      check(e[3]===-d12,"pair12");check(e[5]===-d13,"pair13");check(e[6]===-d23,"pair23");
      check(2*e[1]===qs[0]-s+2*d12+2*d13,"singleton1");check(2*e[2]===qs[1]-s+2*d12+2*d23,"singleton2");check(2*e[4]===qs[2]-s+2*d13+2*d23,"singleton3");
      check(2*e[0]===s-qs.reduce((a,b)=>a+b,0)-2*ds,"empty");check(e[7]===0,"triple");
      const l=e.reduce((a,b)=>a+Math.abs(b),0);check(l<=4*ds+qa+2*s,"local L1");L+=l;edgeCharge+=ds;vertexCharge+=qa;
      if(s===0){exactTriangles++;check(l===0,"exact saturation");}
      if(paley17){paley17Triangles++;check(t===0&&x[0]===2&&x[7]===0&&x.slice(1,7).every(z=>z===2),"Paley17 profile");}
    }
    check(24*M===n*(n-1)*(n-5)+3*Q,"Goodman triangles");check(edgeCharge<=T*D,"edge charges");check(2*vertexCharge<=(n-1)*T*q.reduce((a,b)=>a+Math.abs(b),0),"vertex charges");check(L<=4*T*D+vertexCharge+2*s*M,"aggregate actual charge");check(2*L<=8*T*D+(n-1)*T*q.reduce((a,b)=>a+Math.abs(b),0)+4*s*M,"aggregate L1");
  }
  for(let n=2;n<=6;n++){const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);for(let m=0;m<2**pairs.length;m++){const A=Array.from({length:n},()=>Array(n).fill(0));pairs.forEach(([i,j],b)=>A[i][j]=A[j][i]=(m>>b)&1);examine(A);}}
  for(const n of [5,13,17,29,37]){const sq=new Set(Array.from({length:n-1},(_,i)=>(i+1)**2%n));const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i!==j&&sq.has((i-j+n)%n))));examine(A,n===17);}
  return {graphs,triangles,checks,exactTriangles,paley17Triangles,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
