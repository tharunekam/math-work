function audit(){
 const c={square_three_class_graphs:0,negative_mean_controls:0,negative_mean_all_classes:0,negative_nonempty_hubs:0,positive_bad_hub_edges:0,negative_norm_checks:0,negative_lower_checks:0,exceptional_incidence_checks:0,large_integer_budget_checks:0,large_integer_gap_checks:0};
 const sum=a=>a.reduce((s,x)=>s+x,0),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const ck=(x,m)=>{if(!x)throw Error(m)};
 function check(A){
  const n=A.length,D=Math.sqrt(n);if(!Number.isInteger(D)||D%2)return;
  const g=A.map(sum);if(Math.min(...g)<D-1||Math.max(...g)>D+1)return;
  const P=A.map(a=>A.map(b=>dot(a,b)));if(P.some((a,i)=>a.some((v,j)=>i!==j&&v>1)))return;
  const x=g.map(v=>v-D),H=x.map(v=>+(v===1)),M=x.map(v=>+(v===0)),C=x.map(v=>+(v===-1));
  const h=sum(H),l=sum(C),m=sum(M),delta=h-l,w=-delta;
  c.square_three_class_graphs++;if(w<=0)return;
  c.negative_mean_controls++;c.negative_mean_all_classes+=+(h>0&&m>0&&l>0);
  const L=P.map((a,i)=>a.map((v,j)=>+(i!==j&&v===0))),ell=L.map(sum);
  const y=A.map((a,i)=>dot(a,x)-1+x[i]),z=y.map((v,i)=>v+x[i]),Az=A.map(a=>dot(a,z));
  const T=[],hub=new Set();for(let i=0;i<n;i++)if(H[i]&&ell[i]===1){const j=L[i].indexOf(1);if(C[j]){T.push(i);hub.add(j)}}
  const bad=H.map((v,i)=>+(v&&!T.includes(i))),p=hub.size,h0=T.length,t=sum(bad);
  const a=bad.map((v,i)=>v*sum([...hub].map(j=>A[i][j]))),e=sum(a);
  c.negative_nonempty_hubs+=+(p>0);c.positive_bad_hub_edges+=+(e>0);
  const S=sum(y.map((v,i)=>v*(v-1)-2*H[i]));
  let Q=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(L[i][j])Q+=4*(H[i]*M[j]+M[i]*H[j])+2*M[i]*M[j]+8*H[i]*H[j];
  const B=S+Q;
  ck(B===m*(D+3)-2*D*D+(3*D+4)*w+w*w&&S>=0&&4*t<=B,"negative ledger");
  ck(e*e<=t*(e+p*p),"exceptional pair capacity");
  ck((D+2)*p<=2*h0+2*e+m*D+S/2+(D+2)*w,"negative incidence cap");c.exceptional_incidence_checks++;
  ck(dot(z,z)<=2*B+3*m+(D+2)*w,"negative norm");c.negative_norm_checks++;
  const W=-sum([...hub].map(i=>Az[i]));
  ck(W>=D*D-m-w-B-4*p,"negative lower");c.negative_lower_checks++;
  ck(W*W<=dot(z,z)*p*(D+p),"weighted norm");
 }
 for(let mask=0;mask<64;mask++){const A=Array.from({length:4},()=>Array(4).fill(0));let k=0;for(let i=0;i<4;i++)for(let j=0;j<i;j++)A[i][j]=A[j][i]=(mask>>k++)&1;check(A)}
 function gf4(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7}return c}
 const pts=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)pts.push([1,a,b]);for(let b=0;b<4;b++)pts.push([0,1,b]);pts.push([0,0,1]);
 const A=pts.map((a,i)=>pts.map((b,j)=>+(i!==j&&a.reduce((s,v,k)=>s^gf4(v,b[k]),0)===0)));
 function visit(start,arr){if(arr.length===5){const keep=A.map((_,i)=>i).filter(i=>!arr.includes(i));check(keep.map(i=>keep.map(j=>A[i][j])));return}for(let i=start;i<=21-(5-arr.length);i++)visit(i+1,[...arr,i])}
 visit(0,[]);
 for(let D=10000n;D<=30000n;D+=2n){
  const m=101n*D/50n,B0=m*(D+3n)-2n*D*D,p=37n*D/10n;
  for(const w of [0n,1n,D/2000n,D/1000n]){
   const B=B0+(3n*D+4n)*w+w*w;
   ck(40n*B<=D*D,"negative budget");c.large_integer_budget_checks++;
   ck(100n*(D*D-m-w-B-4n*p)>=97n*D*D,"negative lower threshold");
   ck(1000n*(2n*B+3n*m+(D+2n)*w)<=52n*D*D,"negative norm threshold");
   ck(52n*D*D*p*(D+p)*10000n<9409n*1000n*D**4n,"negative strict gap");c.large_integer_gap_checks++;
  }
 }
 return c
}
console.log(JSON.stringify(audit(),null,2));
