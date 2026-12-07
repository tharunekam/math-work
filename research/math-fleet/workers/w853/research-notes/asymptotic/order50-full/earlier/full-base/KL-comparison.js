"use strict";
function sample(f){
 const n=f.length,t=Math.round(21*n/61),h=Math.floor(n/2),sizes=[t,h-t,n-h-t,t],G=4,cs=sizes.flatMap((v,g)=>Array(v).fill(g)),rank=sizes.map((v,i)=>i).sort((a,b)=>sizes[a]-sizes[b]),last=rank.pop(),step=[];let count=1;for(const g of rank){step.push(count);count*=sizes[g]+1;}
 let xs=Array(n).fill(1);for(let k=0;k<85;k++)xs=xs.map((v,i)=>Math.sqrt(v/xs.reduce((s,x,j)=>s+f[Math.abs(i-j)]*x,0)));const weights=xs.map(x=>BigInt(Math.max(1,Math.round(x*n*10000))));
 const M=f.map((_,i)=>weights.map((v,j)=>v*BigInt(f[Math.abs(i-j)]))),B=M.map(a=>{const w=Array(G).fill(0n);a.forEach((v,j)=>w[cs[j]]+=v);return w;});
 const used=new Int16Array(count),can=rank.map(()=>new Uint8Array(count));for(let s=0;s<count;s++)for(let k=0;k<rank.length;k++){const digit=Math.floor(s/step[k])%(1+sizes[rank[k]]);used[s]+=digit;can[k][s]=+(digit<sizes[rank[k]]);}
 let dp=Array(count).fill(0n);dp[0]=1n;const forward=[];for(let i=0;i<n;i++){forward.push(dp);let next=Array(count).fill(0n);for(let s=0;s<count;s++)if(dp[s]){if(i-used[s]<sizes[last])next[s]+=dp[s]*B[i][last];for(let k=0;k<rank.length;k++)if(can[k][s])next[s+step[k]]+=dp[s]*B[i][rank[k]];}dp=next;}const Z=dp[count-1];const F=Array(n);let rev=Array(count).fill(0n);rev[count-1]=1n;
 for(let i=n-1;i>=0;i--){const a=F[i]=Array(G).fill(0n),next=Array(count).fill(0n);
  for(let s=0;s<count;s++){const d=i-used[s];if(d<0||d>sizes[last])continue;if(d<sizes[last]){a[last]+=forward[i][s]*rev[s];next[s]+=rev[s]*B[i][last];}for(let k=0;k<rank.length;k++)if(can[k][s]){const r=rev[s+step[k]];a[rank[k]]+=forward[i][s]*r;next[s]+=B[i][rank[k]]*r;}}if(a.reduce((v,b,g)=>v+b*B[i][g],0n)!==Z)throw Error('row marginal');rev=next;}
 const e=M.map((_,j)=>Z-M.reduce((a,v,i)=>a+v[j]*F[i][cs[j]],0n)),U=10n**15n,ceil=(a,b)=>(a+b-1n)/b,p=4n;let oldLo=0n,oldHi=0n,newCost=0n;for(let g=0;g<G;g++){const ids=cs.map((v,i)=>v===g?i:-1).filter(i=>i>=0),low=M.map((v,i)=>F[i][g]*ids.reduce((a,j)=>a<v[j]?a:v[j],v[ids[0]])),Lg=low.reduce((s,v)=>s+v,0n);if(ids.reduce((s,j)=>s+e[j],0n)!==0n||!Lg||ids.some(j=>e[j]<-Lg))throw Error('repair');const q=U*ids.reduce((s,j)=>s+e[j]**2n,0n),den=Z*Lg;oldLo+=q/den;oldHi+=ceil(q,den);let group=0n;
  for(let i=0;i<n;i++)if(low[i])for(const j of ids){const b=Lg*M[i][j]*F[i][g],c=low[i]*e[j];if(!b||!c)continue;const NN=U*c*c,den=Z*Lg;if(c>=0n){group+=ceil(NN,2n*p*den*b);for(let a=1n;a<p;a++)group+=ceil(NN*(p-a),p*den*(p*b+a*c));}else{for(let a=1n;a<2n*p;a+=2n)group+=ceil(NN*(2n*p-a),p*den*(2n*p*b+a*c));}}
  const prev=ceil(q,den);newCost+=group<prev?group:prev;
 }
 return {n,groups:sizes,oldLower:String(oldLo),oldUpper:String(oldHi),newUpper:String(newCost),unit:String(U),factorGainLower:Number((U-newCost)*U/(U-oldLo))/Number(U)-1};
}
module.exports={sample};