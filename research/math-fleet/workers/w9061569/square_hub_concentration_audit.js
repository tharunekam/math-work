function audit(){
 const cnt={graphs:0,profiles:0,three_nonempty:0,clean_high:0,distinct_hub_pairs:0,shared_hub_pairs:0,propagation_checks:0,square_high_mean:0,square_hub_nonempty:0,ledger_checks:0,capacity_checks:0,weighted_norm_checks:0,scalar_threshold_checks:0,square_D4_candidates:0,square_D4_profiles:0};
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const sum=a=>a.reduce((s,x)=>s+x,0);
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 function check(A,filterSquare=false){
  const n=A.length,g=A.map(sum),P=A.map((row,i)=>A.map((r,j)=>dot(row,r)));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(P[i][j]>1)return;
  if(filterSquare&&!(Math.min(...g)>=3&&Math.max(...g)<=5&&sum(g)>=4*n))return;
  cnt.graphs++;
  const L=P.map((row,i)=>row.map((v,j)=>+(i!==j&&v===0))),ell=L.map(sum);
  for(let D=Math.max(2,Math.max(...g)-1);D<=Math.min(...g)+1;D++){
   if(D%2)continue;
   const r=n-D*D,x=g.map(v=>v-D),H=x.map(v=>+(v===1)),C=x.map(v=>+(v===-1)),M=x.map(v=>+(v===0));
   const h=sum(H),l=sum(C),m=sum(M),delta=h-l;
   const y=A.map((row,i)=>dot(row,x)-1+x[i]),z=y.map((v,i)=>v+x[i]),Az=A.map(row=>dot(row,z));
   cnt.profiles++;cnt.three_nonempty+=+(h>0&&l>0&&m>0);
   for(let i=0;i<n;i++){
    assert(Az[i]-z[i]===delta+r+x[i]*x[i]-3*x[i]-dot(L[i],x.map(v=>1+v)),"propagation");cnt.propagation_checks++;
   }
   const clean=[]; const partner=new Map();
   for(let i=0;i<n;i++)if(H[i]&&ell[i]===1){
    const j=L[i].indexOf(1);if(C[j]){assert(A[i][j]===1,"owner edge");clean.push(i);partner.set(i,j);}
   }
   cnt.clean_high+=clean.length;
   const hubs=[...new Set(partner.values())],p=hubs.length,h0=clean.length,t=h-h0;
   for(let a=0;a<h0;a++)for(let b=a+1;b<h0;b++){
    const i=clean[a],j=clean[b],ci=partner.get(i),cj=partner.get(j);
    assert(A[i][cj]===A[j][ci],"commutator");
    if(ci!==cj){assert(A[i][cj]===0,"cross hub");cnt.distinct_hub_pairs++}
    else cnt.shared_hub_pairs++;
   }
   for(const i of clean)assert(sum(hubs.map(j=>A[i][j]))===1,"unique hub incidence");
   if(r!==0||delta<0)continue;
   cnt.square_high_mean++;cnt.square_hub_nonempty+=+(p>0);
   if(D===4)cnt.square_D4_profiles++;
   const S=sum(y.map((v,i)=>v*(v-1)-2*H[i]));
   let eHM=0,eHH=0,eMM=0;
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(L[i][j]){
     eHM+=H[i]*M[j]+M[i]*H[j]; eHH+=H[i]*H[j];eMM+=M[i]*M[j];
   }
   const Q=4*eHM+2*eMM+8*eHH,B=S+Q;
   assert(S>=0&&B===m*(D+3)-2*D*D-(3*D+4)*delta+delta*delta,"ledger");
   assert(4*t<=B,"bad count");cnt.ledger_checks++;
   assert(2*(D+2)*p<=2*(D+2)*t+4*h0+2*m*D+S,"hub cap");cnt.capacity_checks++;
   const W=-sum(hubs.map(i=>Az[i]));
   assert(W>=D*D-m-B-(delta+4)*p,"signed lower");
   assert(dot(z,z)<=2*B+3*m,"norm");
   assert(W*W<=(2*B+3*m)*p*(D+p),"weighted upper");cnt.weighted_norm_checks++;
  }
 }
 for(let n=2;n<=6;n++){
  const pairs=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs.push([i,j]);
  for(let mask=0;mask<2**pairs.length;mask++){
   const A=Array.from({length:n},()=>Array(n).fill(0));
   for(let b=0;b<pairs.length;b++)if((mask>>b)&1){const [i,j]=pairs[b];A[i][j]=A[j][i]=1}
   check(A);
  }
 }
 function gf4(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7;}return c}
 function polarity(q){
  const pts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)pts.push([1,a,b]);
  for(let b=0;b<q;b++)pts.push([0,1,b]);pts.push([0,0,1]);
  return pts.map((p,i)=>pts.map((v,j)=>+(i!==j&&(q===4?p.reduce((s,a,k)=>s^gf4(a,v[k]),0):dot(p,v)%q)===0)));
 }
 for(const q of [2,3,4,5,7,11])check(polarity(q));
 const A=polarity(4);
 function visit(start,arr){if(arr.length===5){cnt.square_D4_candidates++;const keep=A.map((_,i)=>i).filter(i=>!arr.includes(i));const g=keep.map(i=>sum(keep.map(j=>A[i][j])));if(Math.min(...g)>=3&&Math.max(...g)<=5&&sum(g)>=64)check(keep.map(i=>keep.map(j=>A[i][j])),true);return}
 for(let i=start;i<=21-(5-arr.length);i++)visit(i+1,[...arr,i])}
 visit(0,[]);
 for(let D=600n;D<20000n;D+=2n){assert((D*D-28n*D)**2n>540n*D**3n,"threshold");cnt.scalar_threshold_checks++}
 for(let K=0n;K<=10000n;K++){
  const b=K+10n,D=100n*b**3n;
  assert(D>=4n*b*b&&D>24n*b**3n&&b/4n+4n<=b,"general threshold");
  assert((D*D-2n*b*b*D)**2n>6n*b**3n*D**3n,"general contradiction");cnt.scalar_threshold_checks++;
 }
 return cnt
}
console.log(JSON.stringify(audit(),null,2));
