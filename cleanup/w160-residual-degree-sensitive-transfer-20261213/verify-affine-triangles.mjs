// W160: exact rational upper bounds for normalized positive cross slack.
import {readFileSync} from 'node:fs';
function triangleCensus(src,graph) {
 const S=1000000,N=524,H=2*N,Sb=BigInt(S), sum=v=>v.reduce((a,b)=>a+b,0n),assert=(x,m)=>{if(!x)throw Error(m)};
 const rows=[...src.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),t:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 assert(rows.length===N&&graph.edges.length===41,"shape");
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges){assert(i<j&&!A[i][j],"edge");A[i][j]=A[j][i]=1n}
 const mul=v=>A.map(r=>sum(r.map((a,i)=>a*v[i]))),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const hs=rows.flatMap(({n,t})=>t.map(v=>{assert(v.length===16&&v.every(x=>x>=0n)&&2n*sum(v)===n,"mass");let d=mul(v);return {n,v,d,u:n*n-25n*dot(v,d)}}));
 const costs=new Int32Array(H*H);let positivePairs=0,validHalves=hs.filter(h=>h.u>=0n).length,roundChecks=0;
 for(let a=0;a<H;a++)for(let b=a+1;b<H;b++){
   const x=hs[a],y=hs[b],c=25n*dot(x.d,y.v)-x.n*y.n;let r;
   if(x.u<0n||y.u<0n)r=S+1;
   else if(c<=0n)r=0;
   else if(c*c>x.u*y.u)r=S+1;
   else {let lo=0,hi=S,den=x.u*y.u,num=c*c*Sb*Sb;
     while(lo<hi){let mid=(lo+hi)>>>1;if(BigInt(mid)*BigInt(mid)*den>=num)hi=mid;else lo=mid+1}
     r=lo;assert(r>0&&BigInt(r)*BigInt(r)*den>=num&&BigInt(r-1)*BigInt(r-1)*den<num,"ceil");roundChecks++;positivePairs++;
   }
   costs[a*H+b]=costs[b*H+a]=r;
 }
 const get=(a,b)=>costs[a*H+b], edge=new Uint8Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(get(2*i+a,2*j+b)<=S)edge[i*N+j]=1}
 let total=0,edgewise=0,common=0,cert=0,zero=0,extraExample=null,commonButNoBudget=null,certAssignments=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++){
   total++;if(!edge[i*N+j]||!edge[i*N+k]||!edge[j*N+k])continue;edgewise++;
   let c=false,d=false,z=false,witness=null;
   for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let e=0;e<2;e++){
     const x=get(2*i+a,2*j+b),y=get(2*i+a,2*k+e),q=get(2*j+b,2*k+e);
     if(x>S||y>S||q>S)continue;c=true;
     if(x+y<=S&&x+q<=S&&y+q<=S){d=true;certAssignments++;if(!witness)witness=[i,j,k,a,b,e,x,y,q]}
     if(x===0&&y===0&&q===0)z=true;
   }
   if(c)common++;if(d)cert++;if(z)zero++;
   if(d&&!z&&!extraExample)extraExample=witness;
   if(c&&!d&&!commonButNoBudget)commonButNoBudget=[i,j,k];
 }
 // An independent rational check of the reported example: use edge list directly.
 if(extraExample){let [i,j,k,a,b,e,x,y,q]=extraExample;let h=[hs[2*i+a],hs[2*j+b],hs[2*k+e]];
   for(const [l,r,t] of [[0,1,x],[0,2,y],[1,2,q]]){let m=h[l],n=h[r],cross=25n*graph.edges.reduce((s,[a,b])=>s+m.v[a]*n.v[b]+m.v[b]*n.v[a],0n)-m.n*n.n;
     assert(m.u>=0n&&n.u>=0n&&(cross<=0n||BigInt(t)*BigInt(t)*m.u*n.u>=cross*cross*Sb*Sb),"independent edge");
   }}
 return {centers:N,validHalves,total,edgewise,commonPairwise:common,certifiedTriangles:cert,allCrossAtMostBound:zero,additionalBudgetTriangles:cert-zero,certAssignments,positivePairs,roundChecks,extraExample,commonButNoBudget,scale:S};
}
console.log(JSON.stringify(triangleCensus(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8'))),null,2));
