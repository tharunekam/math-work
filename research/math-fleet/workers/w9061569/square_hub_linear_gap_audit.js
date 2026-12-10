function audit(){
 const c={graphs:0,square_profiles:0,nonempty_hubs:0,positive_bad_to_hub:0,incidence_checks:0,sharp_pair_checks:0,scalar_budget_checks:0,scalar_gap_checks:0,positive_exceptional_incidences:0};
 const sum=a=>a.reduce((s,x)=>s+x,0),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const ck=(x,m)=>{if(!x)throw Error(m)};
 function check(A){
  const n=A.length,D=Math.sqrt(n);if(!Number.isInteger(D)||D%2)return;
  const g=A.map(sum);
  if(Math.min(...g)<D-1||Math.max(...g)>D+1||sum(g)<n*D)return;
  const P=A.map(a=>A.map(b=>dot(a,b)));
  if(P.some((a,i)=>a.some((v,j)=>i!==j&&v>1)))return;
  const x=g.map(v=>v-D),H=x.map(v=>+(v===1)),M=x.map(v=>+(v===0)),C=x.map(v=>+(v===-1));
  const h=sum(H),l=sum(C),m=sum(M),delta=h-l,L=P.map((a,i)=>a.map((v,j)=>+(i!==j&&v===0))),ell=L.map(sum);
  const y=A.map((a,i)=>dot(a,x)-1+x[i]);
  const T=[],hub=new Set();for(let i=0;i<n;i++)if(H[i]&&ell[i]===1){const j=L[i].indexOf(1);if(C[j]){T.push(i);hub.add(j)}}
  const bad=H.map((v,i)=>+(v&&!T.includes(i))),p=hub.size,h0=T.length,t=sum(bad);
  const a=bad.map((v,i)=>v*sum([...hub].map(j=>A[i][j]))),e=sum(a);
  const S=sum(y.map((v,i)=>v*(v-1)-2*H[i]));
  c.graphs++;c.square_profiles++;c.nonempty_hubs+=+(p>0);c.positive_bad_to_hub+=+(e>0);
  ck(sum(a.map(v=>v*(v-1)))<=p*(p-1),"ordered pairs");ck(e*e<=t*(e+p*p),"Cauchy");
  ck((D+2)*p<=2*h0+2*e+m*D+S/2,"hub cap");
  if(1600*t<=9*D*D)ck(40*e<=40*t+3*D*p,"exceptional incidence");
  c.incidence_checks++;c.sharp_pair_checks+=+(sum(a.map(v=>v*(v-1)))===p*(p-1));
 }
 for(let mask=0;mask<64;mask++){
  const A=Array.from({length:4},()=>Array(4).fill(0));let k=0;
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)A[i][j]=A[j][i]=(mask>>k++)&1;
  check(A)
 }
 function gf4(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7}return c}
 const pts=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)pts.push([1,a,b]);for(let b=0;b<4;b++)pts.push([0,1,b]);pts.push([0,0,1]);
 const A=pts.map((a,i)=>pts.map((b,j)=>+(i!==j&&a.reduce((s,v,k)=>s^gf4(v,b[k]),0)===0)));
 function visit(start,arr){if(arr.length===5){const keep=A.map((_,i)=>i).filter(i=>!arr.includes(i));check(keep.map(i=>keep.map(j=>A[i][j])));return}
  for(let i=start;i<=21-(5-arr.length);i++)visit(i+1,[...arr,i])}
 visit(0,[]);
 for(let D=10000n;D<=30000n;D+=2n){
  const m=101n*D/50n,B0=m*(D+3n)-2n*D*D;
  ck(1000n*B0<=21n*D*D,"budget");
  for(const delta of [0n,1n,21n*D/2000n,21n*D/1000n,2n*D]){
   const B=B0-(3n*D+4n)*delta+delta*delta;
   if(B<0n)continue;
   ck(1000n*B<=21n*D*D&&1000n*delta<=21n*D,"budget delta");c.scalar_budget_checks++;
   const p=18n*D/5n;
   ck(10n*(D*D-m-B-(delta+4n)*p)>=9n*D*D,"lower");
   ck(1000n*(2n*B+3n*m)<=43n*D*D,"norm");
   ck(43n*D*D*p*(D+p)*100n<81n*1000n*D**4n,"strict gap");c.scalar_gap_checks++;
  }
 }
 // Exhaust all small abstract bipartite C4-free incidence matrices up to 4x4.
 for(let mask=0;mask<65536;mask++){
  const a=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>(mask>>(4*i+j))&1));
  if(a.some((v,i)=>a.some((w,j)=>i!==j&&dot(v,w)>1)))continue;
  const t=4,p=4,e=sum(a.map(sum));ck(e*e<=t*(e+p*p),"abstract Cauchy");
  const D=40;ck(40*e<=40*t+3*D*p,"abstract exceptional incidence");c.positive_exceptional_incidences+=+(e>0);
 }
 return c
}
console.log(JSON.stringify(audit(),null,2));
