function run(){
 const c={matrices:0,nonzero:0,light_pairs:0,zero_branch:0,nonzero_branch:0,anomaly_rows:0,positive_exterior:0,positive_internal:0,exact_trade_pairs:0,thresholds:0,strict_improvement:0};
 const ok=(b)=>{if(!b)throw Error("audit inequality")};
 const sum=a=>a.reduce((x,y)=>x+y,0), pos=a=>Math.max(0,a);
 function audit(B){
  const n=B.length,d=sum(B[0]);ok(n===d*d-d+1);ok(B.every((row,i)=>sum(row)===d&&row.every((v,j)=>v===B[j][i])));
  const E=B.map((row,i)=>B.map((col,j)=>sum(row.map((v,k)=>v*col[k]))-(i===j?d:1)));
  const S=Array.from({length:n},(_,i)=>i).filter(i=>E[i].some(v=>v!==0)),O=Array.from({length:n},(_,i)=>i).filter(i=>!S.includes(i));
  const m=S.length,pi=E.map(row=>sum(row.map(pos))),p=sum(pi),r=B.map(row=>sum(S.map(i=>row[i])));
  c.matrices++;if(!p)return;c.nonzero++;
  ok(E.every((row,i)=>row[i]===0&&sum(row)===0));ok(O.every(i=>r[i]!==1));
  ok(m*(m-d)===sum(S.map(i=>(r[i]-1)**2))+sum(O.map(i=>r[i]*(r[i]-2))));
  for(let jj=0;jj<m;jj++)for(let kk=jj+1;kk<m;kk++){
   const j=S[jj],k=S[kk], H=[j,k],other=S.filter(i=>!H.includes(i));
   const L=other.filter(i=>other.every(v=>E[i][v]===0)), X=other.filter(i=>!L.includes(i));
   if(!L.length)continue; const l=L.length,x=X.length,e=E[j][k],w=B.map(row=>row[j]-row[k]);
   ok(L.every(i=>E[i][j]!==0&&E[i][j]===-E[i][k]));ok(O.every(i=>w[i]===0));ok(p>=2*l+Math.abs(e));
   const a=L.map(i=>E[i][j]);ok(L.every((i,z)=>a[0]*w[i]===a[z]*w[L[0]]));
   ok(sum(w.map(v=>v*v))===2*(d-1-e));c.light_pairs++;
   if(w[L[0]]===0){ok(L.every(i=>w[i]===0));ok(2*(d-1-e)<=x+2);c.zero_branch++;continue;}
   ok(L.every(i=>Math.abs(w[i])===1));ok(l<=2*(d-1-e));c.nonzero_branch++;
   const common=O.filter(i=>B[i][j]&&B[i][k]).length;ok(common<=1+e&&2*common<=2*d-l);
   if(x===0){ok(e===0&&p===4*d-8);let alpha=B[j][j]-B[j][k];ok(Math.abs(alpha)===1);const R=B.map(row=>row.slice());R[j][j]-=alpha;R[k][k]-=alpha;R[j][k]+=alpha;R[k][j]+=alpha;
     ok(R.every((row,i)=>row.every((v,z)=>v===0||v===1)&&sum(row)===d));ok(R.every((row,i)=>R.every((col,z)=>sum(row.map((v,h)=>v*col[h]))===(i===z?d:1))));c.exact_trade_pairs++;}
   for(const i of X){const P=sum(X.map(v=>pos(E[i][v]))), M=sum(X.map(v=>pos(-E[i][v])));ok(r[i]<=x+4+E[i][j]+E[i][k]);ok(d-r[i]<=x-1+common+P);ok(E[i][j]+E[i][k]+P===M&&M<=pi[i]);ok(d<=2*x+3+common+pi[i]);c.anomaly_rows++;if(d-r[i]>0)c.positive_exterior++;if(P>0)c.positive_internal++;}
  }
 }
 // Exhaust all symmetric 3 by 3 matrices with row sum 2.
 for(let bits=0;bits<64;bits++){const B=Array.from({length:3},()=>Array(3).fill(0));let z=0;for(let i=0;i<3;i++)for(let j=i;j<3;j++)B[i][j]=B[j][i]=(bits>>z++)&1;if(B.every(row=>sum(row)===2))audit(B);}
 let seen=0;const B=Array.from({length:7},()=>Array(7).fill(0)),rem=Array(7).fill(3);
 function gen(i){if(i===7){ok(rem.every(x=>x===0));if(seen++%13===0)audit(B);return;}for(let mask=0;mask<(1<<(7-i));mask++){let count=0;for(let j=i;j<7;j++)count+=(mask>>(j-i))&1;if(count!==rem[i])continue;const js=[];for(let j=i+1;j<7;j++)if((mask>>(j-i))&1)js.push(j);if(js.some(j=>rem[j]===0))continue;B[i][i]=mask&1;const old=rem[i];rem[i]=0;for(const j of js){B[i][j]=B[j][i]=1;rem[j]--;}gen(i+1);for(const j of js){B[i][j]=B[j][i]=0;rem[j]++;}rem[i]=old;B[i][i]=0;}}
 gen(0);c.enumerated_order7=seen;
 // Exact projective polarity matrices over prime fields and single/multiple loop trades.
 for(const q of [2,3,5,7,11]){
   const pts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)pts.push([1,a,b]);for(let a=0;a<q;a++)pts.push([0,1,a]);pts.push([0,0,1]);
   const A=pts.map(v=>pts.map(w=>Number(sum(v.map((z,i)=>z*w[i]))%q===0)));audit(A);
   const abs=A.map((row,i)=>i).filter(i=>A[i][i]);const pairs=[];for(const i of abs)for(const j of abs)if(i<j&&!A[i][j])pairs.push([i,j]);
   for(const [i,j] of pairs.slice(0,6)){const R=A.map(row=>row.slice());R[i][i]=R[j][j]=0;R[i][j]=R[j][i]=1;audit(R);}
   const R=A.map(row=>row.slice());for(const [i,j] of pairs){if(!R[i][i]||!R[j][j]||R[i][j])continue;R[i][i]=R[j][j]=0;R[i][j]=R[j][i]=1;audit(R);}
 }
 function ceilRoot(n,k){let lo=0n,hi=n+1n;while(hi-lo>1n){const m=(hi+lo)/2n;if(m**k>=n)hi=m;else lo=m;}return hi;}
 for(let i=0n;i<5000n;i++){
   const d=(4097n+i*100n)**2n+i,t=ceilRoot(d,2n),h=ceilRoot(d*d,3n);ok(d>=4096n*t&&t<=h&&h<=d&&h**3n>=d*d);
   const x=h/125n;ok(100n*h-40n*t-5n>=50n*h);ok(2n*d-20n*t-2n-x>0n);
   ok(200n*h>80n*t+12n+5n*x);ok(200n*h>100n*t+5n*x+14n);
   if(8n*(5n*d-100n*h)>33n*d)c.strict_improvement++;
   c.thresholds++;
 }
 return c;
}
console.log(JSON.stringify(run(),null,2));
