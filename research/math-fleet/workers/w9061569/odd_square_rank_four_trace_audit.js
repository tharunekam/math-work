"use strict";
function audit(){
let graphs=0,partitions=0,rows=0,positiveRows=0,col2=0,symmetric=0,symPositive=0,repeatEntries=0,symmetricExactS=0;
function check(A,M,C){const n=A.length,L=A.map((r,i)=>r.map((_,j)=>+(i!==j&&!r.some((v,k)=>v&&A[j][k]))));const R=M.map(i=>C.map(j=>L[i][j])),S=M.map(i=>C.map(j=>A[i][j]));
const E=C.map((c,x)=>C.map((d,y)=>x===y?0:R.reduce((s,r)=>s+r[x]*r[y],0)-L[c][d]));const Z=E.map(r=>r.some(x=>x!==0));
const K=S.map(s=>R.map(r=>s.reduce((p,v,x)=>p+v*r[x],0)));const z=R.map(r=>r.reduce((p,v,x)=>p+v*Z[x],0));
partitions++;
for(let i=0;i<M.length;i++){let g=0;for(let x=0;x<C.length;x++)for(let y=0;y<C.length;y++)g+=S[i][x]*E[x][y]*S[i][y];let rhs=K[i].reduce((p,k)=>p+k*(k-1),0);if(g!==rhs)throw Error("diagonal");rows++;if(g>0)positiveRows++;for(let j=0;j<M.length;j++)if(K[i][j]>=2){repeatEntries++;for(let x=0;x<C.length;x++)if(S[i][x]&&R[j][x]&&!Z[x])throw Error("support");if(K[i][j]>z[j])throw Error("overlap");}}
if(!C.every((c,x)=>R.reduce((p,r)=>p+r[x],0)===2&&S.reduce((p,r)=>p+r[x],0)<=2))return;
col2++;
if(!K.every((r,i)=>r.every((k,j)=>k===K[j][i])))return;
symmetric++;if(C.every((c,x)=>[0,2].includes(S.reduce((p,r)=>p+r[x],0))))symmetricExactS++;
let g=0;for(let i=0;i<M.length;i++)if(z[i]<=24){for(let j=0;j<M.length;j++)if(K[i][j]>=2&&K[i][j]>z[i])throw Error("symmetry");g+=K[i].reduce((p,k)=>p+k*(k-1),0);}
if(g>92*Z.filter(Boolean).length)throw Error("budget");if(g>0)symPositive++;
}
for(let n=4;n<=6;n++){let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);for(let b=0;b<2**edges.length;b++){let A=Array.from({length:n},()=>Array(n).fill(0));edges.forEach(([i,j],k)=>{if((b>>k)&1)A[i][j]=A[j][i]=1});if(A.some((r,i)=>A.some((s,j)=>i<j&&r.reduce((p,v,k)=>p+v*s[k],0)>1)))continue;graphs++;for(let m=1;m<2**n-1;m++){let M=[],C=[];for(let i=0;i<n;i++)((m>>i)&1?M:C).push(i);if(M.length>=2&&C.length>=2)check(A,M,C);}}}
let traceControls=0,residualChecks=0,thresholdChecks=0;
let w=[2,-1,-1,-1,-1,-1,-1,-1,-1];let H=w.map((x,i)=>w.map((y,j)=>6*+(i===j)-x*y));
for(let u=1;u<=8;u++)for(let v=1;v<=8;v++){let D=u*u+v*v;if(Number.isInteger(Math.sqrt(D)))continue;let eig=[-D,-D+1,2,3];let T=Array.from({length:9},()=>Array(9).fill(0));T[0][0]=D+1;eig.forEach((x,i)=>T[i+1][i+1]=x);for(let i of [5,7]){T[i][i]=u;T[i+1][i+1]=-u;T[i][i+1]=T[i+1][i]=v;}
let B=H.map((r,i)=>H.map(s=>r.reduce((p,x,k)=>p+x*T[k].reduce((q,y,l)=>q+y*s[l],0),0)));
if(B.reduce((p,r,i)=>p+r[i],0)!==36*(D+1+eig.reduce((a,b)=>a+b,0)))throw Error("trace");
for(let mask=0;mask<512;mask++){let heavy=w.map((_,i)=>i).filter(i=>(mask>>i)&1);if(heavy.length>6)continue;let rest=w.map((_,i)=>i).filter(i=>!((mask>>i)&1));let excH=heavy.reduce((p,i)=>p+eig.reduce((q,l,k)=>q+l*H[i][k+1]**2,0),0);let excR=rest.reduce((p,i)=>p+eig.reduce((q,l,k)=>q+l*H[i][k+1]**2,0),0);if(excH+excR!==36*eig.reduce((a,b)=>a+b,0))throw Error("decomposition");let comp=heavy.reduce((p,i)=>p+B[i][i],0)-excH-4*heavy.length*(D+1);if(comp>0&&comp**2>(36*heavy.length)**2*D)throw Error("complement");let F=rest.reduce((p,i)=>p+B[i].reduce((q,x)=>q+x*x,0),0);for(let k=0;k<4;k++){let t=rest.reduce((p,i)=>p+H[i][k+1]**2,0);if(36*eig[k]**2*t>F)throw Error("residual");residualChecks++;}traceControls++;}
}
for(let d=7396;d<=50000;d++){let D=BigInt(d),N=D*D+D+1n,A=(D+1n)*(N-6n);if(A<=0n||A*A<=7396n*D*N*N)throw Error("threshold");thresholdChecks++;}
return {graphs,partitions,rows,positiveRows,repeatEntries,col2,symmetric,symmetricExactS,symPositive,traceControls,residualChecks,thresholdChecks,scope:"Small genuine C4-free graphs test overlap identities; nine-dimensional rational synthetic matrices test trace projection only, not full saturation or completion order."};
}
console.log(JSON.stringify(audit(),null,2));
