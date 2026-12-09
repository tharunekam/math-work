"use strict";
const cases=[[14,229,685665987,692242979,[0,1000,272,1000,374,395,286,266,214,207,153,204,0,1000]],[16,213,710178628,715593055,[1000,378,1000,389,549,371,336,274,246,212,195,166,175,57,535,0]],[20,188,748186060,752147194,[0,1000,304,1000,318,500,348,320,273,245,219,199,181,166,155,137,151,0,836,0]],[24,169,776503751,779589940,[40,1000,317,1000,205,1000,230,396,284,273,238,220,199,185,170,159,146,142,121,146,6,566,0,1000]],[32,141,816227109,818296225,[1000,419,1000,274,1000,193,1000,122,1000,64,393,212,239,206,197,181,171,160,151,143,134,129,121,117,109,109,92,127,0,772,0,1000]],[40,122,843002433,844509086,[0,1000,344,1000,244,1000,181,1000,127,1000,63,1000,0,594,106,231,176,180,164,158,149,142,135,129,123,118,113,109,104,101,96,95,86,100,39,281,0,795,0,1000]],[50,105,866464073,867553714,[40,1000,354,1000,255,1000,196,1000,152,1000,111,1000,61,1000,0,1000,0,311,141,183,158,156,147,141,135,129,125,119,115,111,107,103,100,97,94,90,89,84,85,77,86,57,131,0,493,0,676,0,972,0]],[64,89,888861861,889621356,[1000,445,1000,307,1000,234,1000,187,1000,152,1000,122,1000,90,1000,52,1000,5,1000,0,850,0,640,0,497,0,226,86,149,109,125,109,113,104,105,99,98,94,92,89,87,85,82,81,78,78,73,75,69,74,60,87,13,226,0,369,0,455,0,595,0,837,0,1000]],[100,64,921091225,921474889,[0,1000,376,1000,281,1000,225,1000,187,1000,159,1000,138,1000,121,1000,107,1000,96,1000,88,1000,82,1000,79,855,79,609,80,453,80,331,83,233,89,173,92,157,86,206,57,168,61,120,76,100,81,90,81,84,79,80,76,77,73,74,70,71,68,68,66,65,64,63,62,61,60,59,58,57,56,56,54,54,53,52,52,50,52,45,59,22,128,0,244,0,274,0,313,0,366,0,441,0,555,0,740,0,986,0]],[128,53,935030191,935293335,[0,1000,382,1000,288,1000,232,1000,195,1000,167,1000,146,1000,129,1000,114,1000,101,1000,89,1000,76,1000,63,1000,48,1000,31,1000,11,1000,0,1000,0,932,0,769,0,643,0,546,0,468,0,406,0,355,0,313,0,278,0,248,0,128,51,89,67,77,69,72,68,69,67,66,65,64,63,62,61,60,59,59,57,57,56,56,54,54,53,52,52,51,50,50,49,49,48,47,47,46,46,44,46,42,46,40,48,34,58,13,110,0,178,0,192,0,209,0,229,0,254,0,286,0,326,0,381,0,459,0,575,0,759,0,989,0]]];
function replay(cases){
 const S=10n**30n,P=1000n,L=8,ceil=(a,b)=>(a+b-1n)/b,results=[];let checkedRank=0,checkedParents=0,checkedPairs=0,coefficientRows=0;
 function coefficients(q,r){
  const n=r+1,C=Array.from({length:n+1},()=>Array(n+1).fill(0n));for(let i=0;i<=n;i++){C[i][0]=C[i][i]=1n;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j]}
  function T(j){const a=Array.from({length:q+1},()=>Array(n+1).fill(0n));a[0][0]=1n;for(let s=1;s<=q;s++)for(let v=j*s;v<=n;v++)for(let i=j;i<=v-j*(s-1);i++)a[s][v]+=C[v][i]*a[s-1][v-i];return a}
  const two=T(2),H=Array(q+1).fill(0n);for(let j=2;j<=n;j++){const a=j===2?two:T(j);for(let s=1;s<=Math.min(q,Math.floor(n/j));s++)H[s]+=C[q][s]*a[s][n]*(j===2?2n:1n)}
  const W=[];for(let s=1;s<=q;s++){let fall=1n;for(let t=0;t<=Math.min(s,r);t++){if(t)fall*=BigInt(r-t+1);const w=C[q][s]*C[s][t]*fall*two[s-t][r-t];if(w)W.push([s,t,w])}}
  return {W,H};
 }
 function children(b){return b.flatMap((v,i)=>v?[[...b.slice(0,i),v-1,...b.slice(i+1)]]:[])}
 for(let r=3;r<=8;r++){
  const q=r,{W,H}=coefficients(q,r),A=new Map(),B=Array(q+1).fill(0n),f=[1n];for(let i=1;i<=r+1;i++)f.push(f[i-1]*BigInt(i));function rec(n,left,a){if(left===1){const b=[...a,n],pos=b.filter(x=>x>0),s=pos.length,t=pos.filter(x=>x===1).length,sz=b.reduce((u,v)=>u+v,0),w=f[sz]/b.reduce((u,v)=>u*f[v],1n);
   if(sz===r){let key=s+","+t;A.set(key,(A.get(key)||0n)+w);checkedRank++;let parents=b.flatMap((v,i)=>v===0?[[...b.slice(0,i),1,...b.slice(i+1)]]:[]);let seen=new Set();for(let par of parents){let ch=children(par).filter(c=>c.join(",")!==b.join(","));let same=ch.filter(c=>c.filter(v=>v>0).length===s).length;if(same!==t||ch.length!==s)throw Error("bad child support");for(let c of ch){let k=c.join(",");if(seen.has(k))throw Error("overlapping noncentral children");seen.add(k);checkedPairs++}}}
   else{checkedParents++;if(t===0)B[s]+=w*BigInt(Math.min(...pos))}return}for(let i=0;i<=n;i++)rec(n-i,left-1,[...a,i])}
   rec(r,q,[]);rec(r+1,q,[]);if(A.size!==W.length||W.some(([s,t,w])=>A.get(s+","+t)!==w)||B.some((v,s)=>v!==H[s]))throw Error("coefficient mismatch");
 }
 for(const [r,u,uniform,prior,p0] of cases){
  const q=r,n=r+1,{W,H}=coefficients(q,r),total=BigInt(q)**BigInt(r),p=[0,...p0,0].map(BigInt);if(W.reduce((a,[s,t,w])=>a+w,0n)!==total)throw Error("mass");
  function calculate(bins){
   let num=0n;for(let [s,t,w] of W){let m=q-s,ps=p[s],v=(P-ps)**BigInt(t)*(P-p[s+1])**BigInt(s-t),den=P**BigInt(s);let repair=0n;
    if(m){for(let l=0;l<bins;l++){let a=BigInt(bins-l),e=BigInt(t+1),av=a**e-(a-1n)**e,ad=BigInt(t+1)*BigInt(bins)**BigInt(t);let vu=ceil(S*v*av,den*ad);if(vu>S)throw Error("probability");let surv=S;for(let j=0;j<m;j++)surv=surv*(S-vu)/S;repair+=S-surv;}repair=ceil(repair,BigInt(bins));}
    num+=BigInt(n)*w*(ps*S/P+ceil((P-ps)*repair,P));
   }
   for(let s=1;s<=q;s++)if(H[s])num+=H[s]*ceil(S*(P-p[s])**BigInt(s),P**BigInt(s));
   const den=BigInt(n)*total*S;
   return {num,den,lower:Number((den-num)*1000000000n/den)};
  }
  const independent=calculate(1),shared=calculate(L);if(shared.num>independent.num||shared.lower<prior)throw Error("no improvement");coefficientRows+=W.length;results.push({r,previous:prior,independent:independent.lower,shared:shared.lower,probabilities:p0,rankCoefficientRows:W.length,upperNumerator:shared.num.toString(),upperDenominator:shared.den.toString()});
 }
 return {bins:L,scale:S.toString(),checkedRank,checkedParents,checkedNoncentralChildren:checkedPairs,coefficientRows,results};
}
console.log(JSON.stringify(replay(cases),null,2));
