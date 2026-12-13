// Exact W160 catalogue census and independent affine certificate check.
import {readFileSync} from 'node:fs';
function census(src,prior,graph){
 const assert=(x,m)=>{if(!x)throw Error(m)},sum=v=>v.reduce((s,x)=>s+x,0n);
 const rows=[...src.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),t:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 assert(rows.length===524,"count");
 const E=graph.edges;assert(E.length===41,"edges");
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of E){assert(i<j&&!A[i][j],"edge");A[i][j]=A[j][i]=1n}
 const mul=v=>A.map(row=>sum(row.map((a,i)=>a*v[i]))),dot=(v,w)=>sum(v.map((x,i)=>x*w[i]));
 const profile=(v,n)=>({v,n,d:mul(v),e:dot(v,mul(v))});
 const centers=rows.map(({n,t})=>{assert(t.every(v=>v.length===16&&2n*sum(v)===n),"mass");return {n,w:t[0].map((x,i)=>x+t[1][i]),halves:t.map(v=>profile(v,n))}});
 // Copositivity of a 2x2 slack form: when B>L, (B-L)^2 <= (L-Q0)(L-Q1).
 function pass(a,b){let M=a.n*b.n,M2=M*M,U=M2-25n*a.e*b.n*b.n,V=M2-25n*b.e*a.n*a.n;if(U<0n||V<0n)return false;let W=25n*dot(a.d,b.v)*M-M2;return W<=0n||W*W<=U*V}
 function fill(i,z,j){let c=centers[j],t=centers[i].halves[z],m=c.n,n=t.n;
  let F=t.v.map((v,h)=>v*m<c.w[h]*n?v*m:c.w[h]*n),D=n*m, f=sum(F),g=D-2n*f,H=2n*(D-f);
  let v=F.map((x,h)=>(H-g)*x+g*c.w[h]*n),L=D*H;
  assert(2n*sum(v)===L&&v.every((x,h)=>x>=0n&&x*m<=c.w[h]*L),"fill");
  return profile(v,L);
 }
 // Independently check prior affine certificates with matrix B and slack inequality.
 for(const [j,k,i,z,l,w] of prior.positive)assert(pass(fill(i,z,j),fill(l,w,k)),"prior positive");
 // All catalogue pairs using only their own two original halves.
 const witnesses=[],miss=[];let weak=0;
 for(let j=0;j<centers.length;j++)for(let k=j+1;k<centers.length;k++){
   let hit=null;outer:for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(pass(centers[j].halves[a],centers[k].halves[b])){hit=[j,k,a,b];break outer}
   if(hit)witnesses.push(hit);else miss.push([j,k]);
 }
 // Try unrestricted catalogue-based endpoint fills on the 20 remaining selected stalls.
 const hitSet=new Set(prior.positive.map(x=>x[0]+":"+x[1])),extra=[],still=[];
 for(const [j,k] of prior.gaps){
   if(hitSet.has(j+":"+k))continue;
   const cand=[];for(let l=0;l<centers.length;l++)for(let z=0;z<2;z++)cand.push([l,z]);
   const left=cand.map(([i,z])=>({i,z,h:fill(i,z,j)})).filter(a=>25n*a.h.e<=a.h.n*a.h.n);
   const right=cand.map(([i,z])=>({i,z,h:fill(i,z,k)})).filter(a=>25n*a.h.e<=a.h.n*a.h.n);
   let hit=null;outer:for(const a of left)for(const b of right)if(pass(a.h,b.h)){hit=[j,k,a.i,a.z,b.i,b.z];break outer}
   if(hit)extra.push(hit);else still.push([j,k,left.length,right.length]);
 }
 const ownSet=new Set(witnesses.map(x=>x[0]+":"+x[1])),stalledNew=[...prior.positive,...extra].filter(x=>!ownSet.has(x[0]+":"+x[1])).length;
 return {centers:centers.length,total:witnesses.length+miss.length,ownHalfSegments:witnesses.length,ownHalfMiss:miss.length,priorIndependentChecks:prior.positive.length,extraStalls:extra.length,stillStalled:still.length,stalledNew,unionLowerBound:witnesses.length+stalledNew,extra,still,witnesses};
}
const out=census(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')),JSON.parse(readFileSync(process.argv[4],'utf8')));
let w=new Map(out.witnesses.map(([j,k,a,b])=>[j*524+k,String(1+2*a+b)])),mask="";for(let j=0;j<524;j++)for(let k=j+1;k<524;k++)mask+=w.get(j*524+k)??"0";delete out.witnesses;out.mask=mask;console.log(JSON.stringify(out,null,2));
