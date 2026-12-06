"use strict";
// Enforce individual subset-sum equalities exactly, then bisect on a free
// sign. A floating box search may propose an integer separating covector.
// Verify that covector before it can close a branch.
function buildSystem(system){
 let d=system.variables.length;const eq=system.cells.map(c=>{const terms=c.terms.map(t=>[t.literal-1,t.weight]);if(c.upper>c.lower)terms.push([d++,-1]);return {terms,b:c.lower};});
 const cols=Array.from({length:d},()=>[]);eq.forEach((e,i)=>{for(const [j,w] of e.terms)cols[j].push([i,w]);});
 return {d,eq,cols};
}
function ac(S,D){
 for(let pass=0;pass<=S.d;pass++){
  let changes=0;for(const {terms,b} of S.eq){
   let want=b,Smax=0;const vars=[];
   for(const [j,w] of terms){if(D[j]>=0)want-=D[j]*w;else{if(w<0)want-=w;vars.push([j,Math.abs(w),w<0]);Smax+=Math.abs(w);}}
   if(want<0||want>Smax)return false;if(!vars.length)continue;
   const f=[1n],mask=(1n<<BigInt(want+1))-1n;
   for(const [j,w] of vars){let a=f.at(-1);f.push((a|(a<<BigInt(w)))&mask);}
   let back=1n<<BigInt(want);if(!(back&f.at(-1)))return false;
   for(let i=vars.length-1;i>=0;i--){
    const [j,w,neg]=vars[i],s=BigInt(w),zero=!!(f[i]&back),one=!!((f[i]<<s)&back);
    if(!zero&&!one)return false;
    if(zero!==one){D[j]=(one?1:0)^(neg?1:0);changes++;}
    back|=back>>s;
   }
  }if(!changes)return true;
 }
 throw Error('nonconvergent finite binary propagation');
}
function relaxation(S,D,steps){
 const r=new Float64Array(S.eq.length),b=new Int32Array(r.length),X=new Float64Array(S.d),norm=new Float64Array(S.d);
 for(let i=0;i<S.eq.length;i++){const e=S.eq[i];let v=2*e.b;for(const [j,w] of e.terms){v-=w;if(D[j]>=0)v-=w*(2*D[j]-1);}r[i]=b[i]=v;}
 for(let j=0;j<S.d;j++)if(D[j]<0)for(const [i,w] of S.cols[j])norm[j]+=w*w;
 for(let it=0;it<steps;it++){
  let moved=0;for(let jj=0;jj<S.d;jj++){
   const j=it%2?S.d-1-jj:jj;if(!norm[j])continue;let dot=0;for(const [i,w] of S.cols[j])dot+=r[i]*w;
   let a=Math.max(-1,Math.min(1,X[j]+dot/norm[j])),v=a-X[j];if(!v)continue;X[j]=a;moved+=Math.abs(v);for(const [i,w] of S.cols[j])r[i]-=w*v;
  }
  if(it%16===15||moved<1e-9||it===steps-1){
   const mx=Math.max(...r.map(Math.abs));if(mx<1e-8)break;
   const y=Int32Array.from(r,v=>Math.round(200000*v/mx));let left=0,bound=0;
   for(let i=0;i<r.length;i++)left+=y[i]*b[i];for(let j=0;j<S.d;j++)if(D[j]<0){let v=0;for(const [i,w] of S.cols[j])v+=y[i]*w;bound+=Math.abs(v);}
   if(Math.abs(left)>bound){const Y=Array.from(y,BigInt);let L=0n,U=0n;for(let i=0;i<r.length;i++)L+=Y[i]*BigInt(b[i]);
    for(let j=0;j<S.d;j++)if(D[j]<0){let v=0n;for(const [i,w] of S.cols[j])v+=Y[i]*BigInt(w);U+=v<0n?-v:v;}
    if((L<0n?-L:L)<=U)throw Error('separator verification failed');return {excluded:true,X,norm};
   }if(moved<1e-9)break;
  }
 }
 return {excluded:false,X,norm};
}
function search(system,opts={}){
 const S=buildSystem(system),{nodes=1200,sweeps=48,rootSweeps=256}=opts,stats={nodes:0,dp:0,lp:0,complete:true,rows:null};
 function walk(D){if(++stats.nodes>nodes){stats.complete=false;return;}
  if(!ac(S,D)){stats.dp++;return;}
  if(!D.includes(-1)){let rows=system.rows.slice();for(let j=0;j<system.variables.length;j++)rows[system.variables[j].k-1]+=D[j]?'-':'+';stats.rows=rows;return;}
  const f=relaxation(S,D,stats.nodes===1?rootSweeps:sweeps);if(f.excluded){stats.lp++;return;}
  let ix=-1,best=-1;for(let j=0;j<S.d;j++)if(D[j]<0){const score=Math.sqrt(f.norm[j])*(1.05-Math.abs(f.X[j]));if(score>best){best=score;ix=j;}}
  const first=f.X[ix]>=0?1:0;for(const v of [first,1-first]){const e=D.slice();e[ix]=v;walk(e);if(stats.rows||!stats.complete)return;}
 }
 walk(new Int8Array(S.d).fill(-1));return stats;
}
module.exports={buildSystem,ac,relaxation,search};