"use strict";
function naturalEdges(k){
  const edges=[];
  for(let tier=1;tier<=k;tier++)for(let i=0;i<tier;i++)edges.push({tier,a:i,b:k+tier-1-i});
  return edges;
}
function splitTest(n,ranks) {
  const k=ranks.length,need=naturalEdges(k),edges=[];
  for(let h=0;h<k;h++){let r=ranks[h];for(let i=0;i<r;i++)edges.push([h+1,i,i+n-r]);}
  const owner=Array(n).fill(-1),used=Array(edges.length).fill(false),assignment=[];
  function rec(i) {
    if(i===need.length)return true;
    const e=need[i];
    for(let h=0;h<edges.length;h++){
      const [tier,x,y]=edges[h];if(used[h]||tier>e.tier)continue;
      for(const [u,v]of [[x,y],[y,x]]) {
        if((owner[u]!==-1&&owner[u]!==e.a)||(owner[v]!==-1&&owner[v]!==e.b))continue;
        const ou=owner[u],ov=owner[v];owner[u]=e.a;owner[v]=e.b;used[h]=true;assignment.push([h,u,v]);
        if(rec(i+1))return true;assignment.pop();used[h]=false;owner[u]=ou;owner[v]=ov;
      }
    }
    return false;
  }
  return rec(0);
}
function subEdges(n,ranks,cap) {
 let E=[];
 for(let i=0;i<ranks.length;i++){
  let r=ranks[i],k=Math.min(r,cap);
  const list=k===1?[0]:Array.from({length:k},(_,j)=>Math.round(j*(r-1)/(k-1)));
  for(let v of list)E.push([v,v+n-r,i]);
 }
 return E;
}
function buildBasis(K){
 const M=2*K,rad=M+1,J=2*M+1,place=Array.from({length:K},(_,i)=>rad**i);
 const bin=Array.from({length:M+1},(_,i)=>{const a=[1];for(let j=1;j<=i;j++)a.push(a.at(-1)*(i-j+1)/j);return a});
 const hull=[],lookup=new Int32Array(rad**K).fill(-1);
 function rec(idx,left,p,key){if(idx===K){lookup[key]=hull.length;hull.push({key,p});return}for(let j=0;j<=left;j++)rec(idx+1,left-j,[...p,j],key+j*place[idx]);}rec(0,M,[],0);
 const sh=hull.map(({key,p})=>{const row=[];function go(l,k,pk,w){if(l===K-1){row.push([lookup[k],w]);return}for(let h=0;h<=pk[l];h++){let q=pk.slice();q[l]-=h;q[l+1]+=h;go(l+1,k+h*(place[l+1]-place[l]),q,w*bin[pk[l]][h])}}go(0,key,p,1);return row});
 return{M,K,J,place,hull,lookup,sh};
}
function profile(n,E,B) {
 const {M,K,J,place,hull,lookup,sh}=B,raw=new Float64Array(hull.length*J),ans=new Float64Array(raw.length);
 const ed=E.flatMap(([i,j,k])=>[[i,j,k],[j,i,k]]);
 const R=new Uint8Array(n),C=new Uint8Array(n),V=new Uint8Array(n);let visits=0;
 function rec(h,m,j,key){raw[lookup[key]*J+j]++;visits++;if(m===M)return;
   for(let k=h;k<ed.length;k++){const [u,v,t]=ed[k];if(R[u]||C[v])continue;
    let ext=(V[u]===0)+(V[v]===0);R[u]=C[v]=1;V[u]++;V[v]++;
    rec(k+1,m+1,j+ext,key+place[t]);
    R[u]=C[v]=0;V[u]--;V[v]--;
   }
 }rec(0,0,0,0);
 for(let i=0;i<hull.length;i++)for(let j=0;j<J;j++){const coeff=raw[i*J+j];if(!coeff)continue;for(const [k,w]of sh[i])ans[k*J+j]+=w*coeff;}
 for(let i=0;i<hull.length;i++)for(let j=J-2;j>=0;j--)ans[i*J+j]+=ans[i*J+j+1];
 return {A:ans,visits};
}
function check(n,f,B,base,cap){
 const p=profile(n,subEdges(n,f,cap),B);for(let i=0;i<base.length;i++)if(p.A[i]<base[i])return {good:false,visits:p.visits,base:base[i],actual:p.A[i],vertex:i%B.J,exp:B.hull[Math.floor(i/B.J)].p};return {good:true,visits:p.visits};
}
function verifyLarge() {
  const n=72,B=buildBasis(4),natural=profile(n,subEdges(n,[1,2,3,4],4),B).A;
  let tested=0,split=0,profiles=0;
  for(let a=1;a<=18;a++)for(let b=1;b<=18;b++)for(let c=1;c<=18;c++)for(let d=1;d<=18;d++) {
    if(a===b||a===c||a===d||b===c||b===d||c===d)continue;
    const ranks=[a,b,c,d];tested++;
    if(splitTest(n,ranks)){split++;continue;}
    profiles++;const result=check(n,ranks,B,natural,4);
    if(!result.good)throw Error(JSON.stringify({ranks,result}));
  }
  return {representative:n,unboundedFrom:n,tested,split,profiles,retainedEdgeCapPerBand:4};
}
function bandMatchingNumber(n,r) {
  const d=n-r;let count=0;
  for(let a=0;a<d;a++)count+=Math.floor((Math.floor((n-1-a)/d)+1)/2);
  return count;
}
function verifyFinite() {
  const B=buildBasis(4),natural=profile(72,subEdges(72,[1,2,3,4],4),B).A,records=[];
  for(let n=10;n<=47;n++) {
    const choices=[10,11,13,16].map(t=>Array.from({length:n-1},(_,i)=>i+1).filter(r=>bandMatchingNumber(n,r)<t));
    let eligible=0,finite=0;const passed=[0,0,0,0];
    for(const a of choices[0])for(const b of choices[1])for(const c of choices[2])for(const d of choices[3]) {
      if(a===b||a===c||a===d||b===c||b===d||c===d)continue;
      eligible++;if(2*Math.max(a,b,c,d)<=n)continue;
      finite++;const ranks=[a,b,c,d];
      if(splitTest(n,ranks)){passed[0]++;continue;}
      let found=false;
      for(let cap=4;cap<=6;cap++)if(check(n,ranks,B,natural,cap).good){passed[cap-3]++;found=true;break;}
      if(!found)throw Error(JSON.stringify({n,ranks}));
    }
    records.push({n,eligible,finite,passed});
  }
  return records;
}
module.exports={verifyLarge,verifyFinite};
if(require.main===module)console.log(JSON.stringify({large:verifyLarge(),finite:verifyFinite()},null,2));
