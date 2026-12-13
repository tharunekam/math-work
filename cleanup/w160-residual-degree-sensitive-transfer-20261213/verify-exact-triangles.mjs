// Exact signed three-variable copositivity, original W160 half catalogue.
import {readFileSync} from 'node:fs';
function census(src,graph){
 const N=524,H=2*N,S=1000000,SB=1000000n,assert=(x,m)=>{if(!x)throw Error(m)},sum=v=>v.reduce((s,x)=>s+x,0n);
 const rows=[...src.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),t:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 assert(rows.length===N&&graph.edges.length===41,"shape");
 const hs=rows.flatMap(({n,t})=>t.map(v=>{assert(v.length===16&&v.every(x=>x>=0n)&&2n*sum(v)===n,"mass");let d=Array(16).fill(0n);for(const [i,j] of graph.edges){d[i]+=v[j];d[j]+=v[i]}return{n,v,d,u:n*n-25n*sum(v.map((x,i)=>x*d[i]))}}));
 const c=Array(H*H),D=Array(H*H),cost=new Int32Array(H*H);
 for(let i=0;i<H;i++)for(let j=i+1;j<H;j++){
  const x=hs[i],y=hs[j],v=25n*sum(x.d.map((z,k)=>z*y.v[k]))-x.n*y.n,d=x.u*y.u-v*v;let t;
  if(x.u<0n||y.u<0n||(v>0n&&d<0n))t=S+1;
  else if(v<=0n)t=0;
  else{let lo=0,hi=S;const den=x.u*y.u,num=v*v*SB*SB;while(lo<hi){let m=(lo+hi)>>>1;if(BigInt(m)**2n*den>=num)hi=m;else lo=m+1}t=lo;}
  c[i*H+j]=c[j*H+i]=v;D[i*H+j]=D[j*H+i]=d;cost[i*H+j]=cost[j*H+i]=t;
 }
 const edge=new Uint8Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(cost[(2*i+a)*H+2*j+b]<=S)edge[i*N+j]=1;
 function exact(i,j,k,x,y,z){
  // Pairwise copositivity already checked. With at least two positive excesses, eliminate their common vertex.
  if(x===0&&y===0||x===0&&z===0||y===0&&z===0)return true;
  if(x===0){[i,k]=[k,i]}else if(y===0){[i,j]=[j,i]}
  const ij=i*H+j,ik=i*H+k,jk=j*H+k,A=hs[i].u;
  assert(A>0n&&c[ij]>0n&&c[ik]>0n,"pivot");
  const P=D[ij],Q=D[ik],T=A*c[jk]+c[ij]*c[ik];
  return T<=0n||T*T<=P*Q;
 }
 let total=0,common=0,old=0,cert=0,extras=0,example=null,negative=null,checked=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++){
  total++;if(!edge[i*N+j]||!edge[i*N+k]||!edge[j*N+k])continue;
  let any=false,row=false,ok=false,w=null,bad=null;
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let e=0;e<2;e++){
   const u=2*i+a,v=2*j+b,t=2*k+e,x=cost[u*H+v],y=cost[u*H+t],z=cost[v*H+t];
   if(x>S||y>S||z>S)continue;any=true;
   if(x+y<=S&&x+z<=S&&y+z<=S){row=true;ok=true;}
   else if(!ok){checked++;if(exact(u,v,t,x,y,z)){ok=true;w=[i,j,k,a,b,e,x,y,z]}else bad=[i,j,k,a,b,e];}
  }
  if(any)common++;if(row)old++;if(ok)cert++;
  if(ok&&!row){extras++;if(!example)example=w}
  if(any&&!ok&&!negative)negative=bad;
 }
 assert(total===23842524&&old===12541285&&common===13335010,"baseline");
 return{total,commonPairwise:common,oldBudget:old,exactCopositive:cert,additional:extras,unresolvedCommon:common-cert,schurTests:checked,example,negative};
}
console.log(JSON.stringify(census(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8'))),null,2));
