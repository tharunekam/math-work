"use strict";
const cases=[[14,229,685665987,692242979,[0,1000,272,1000,374,395,286,266,214,207,153,204,0,1000]],[16,213,710178628,715593055,[1000,378,1000,389,549,371,336,274,246,212,195,166,175,57,535,0]],[20,188,748186060,752147194,[0,1000,304,1000,318,500,348,320,273,245,219,199,181,166,155,137,151,0,836,0]],[24,169,776503751,779589940,[40,1000,317,1000,205,1000,230,396,284,273,238,220,199,185,170,159,146,142,121,146,6,566,0,1000]],[32,141,816227109,818296225,[1000,419,1000,274,1000,193,1000,122,1000,64,393,212,239,206,197,181,171,160,151,143,134,129,121,117,109,109,92,127,0,772,0,1000]],[40,122,843002433,844509086,[0,1000,344,1000,244,1000,181,1000,127,1000,63,1000,0,594,106,231,176,180,164,158,149,142,135,129,123,118,113,109,104,101,96,95,86,100,39,281,0,795,0,1000]],[50,105,866464073,867553714,[40,1000,354,1000,255,1000,196,1000,152,1000,111,1000,61,1000,0,1000,0,311,141,183,158,156,147,141,135,129,125,119,115,111,107,103,100,97,94,90,89,84,85,77,86,57,131,0,493,0,676,0,972,0]],[64,89,888861861,889621356,[1000,445,1000,307,1000,234,1000,187,1000,152,1000,122,1000,90,1000,52,1000,5,1000,0,850,0,640,0,497,0,226,86,149,109,125,109,113,104,105,99,98,94,92,89,87,85,82,81,78,78,73,75,69,74,60,87,13,226,0,369,0,455,0,595,0,837,0,1000]],[100,64,921091225,921474889,[0,1000,376,1000,281,1000,225,1000,187,1000,159,1000,138,1000,121,1000,107,1000,96,1000,88,1000,82,1000,79,855,79,609,80,453,80,331,83,233,89,173,92,157,86,206,57,168,61,120,76,100,81,90,81,84,79,80,76,77,73,74,70,71,68,68,66,65,64,63,62,61,60,59,58,57,56,56,54,54,53,52,52,50,52,45,59,22,128,0,244,0,274,0,313,0,366,0,441,0,555,0,740,0,986,0]],[128,53,935030191,935293335,[0,1000,382,1000,288,1000,232,1000,195,1000,167,1000,146,1000,129,1000,114,1000,101,1000,89,1000,76,1000,63,1000,48,1000,31,1000,11,1000,0,1000,0,932,0,769,0,643,0,546,0,468,0,406,0,355,0,313,0,278,0,248,0,128,51,89,67,77,69,72,68,69,67,66,65,64,63,62,61,60,59,59,57,57,56,56,54,54,53,52,52,51,50,50,49,49,48,47,47,46,46,44,46,42,46,40,48,34,58,13,110,0,178,0,192,0,209,0,229,0,254,0,286,0,326,0,381,0,459,0,575,0,759,0,989,0]]];
const previous=[702691186,724876109,759692540,785887373,822955332,848109568,870236001,891489034,922359597,935845156];
function replay(cases,previous){
 const S=10n**30n,P=1000n,L=8,ceil=(a,b)=>(a+b-1n)/b;
 function coeff(r){
  const n=r+1,q=r,C=Array.from({length:n+1},()=>Array(n+1).fill(0n));for(let i=0;i<=n;i++){C[i][0]=C[i][i]=1n;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j]}
  function T(j){let a=Array.from({length:q+1},()=>Array(n+1).fill(0n));a[0][0]=1n;for(let s=1;s<=q;s++)for(let v=j*s;v<=n;v++)for(let i=j;i<=v-j*(s-1);i++)a[s][v]+=C[v][i]*a[s-1][v-i];return a}
  let two=T(2),three=T(3),H2=Array(q+1).fill(0n),H3=Array(q+1).fill(0n);
  for(let s=1;s<=q;s++){H2[s]=2n*C[q][s]*(two[s][n]-three[s][n]);H3[s]=3n*C[q][s]*three[s][n]}
  for(let j=4;j<=n;j++){let a=T(j);for(let s=1;s<=Math.floor(n/j);s++)H3[s]+=C[q][s]*a[s][n]}
  let W=Array.from({length:q+1},()=>[]);for(let s=1;s<=q;s++){let fall=1n;for(let t=0;t<=s;t++){if(t)fall*=BigInt(r-t+1);let w=C[q][s]*C[s][t]*fall*two[s-t][r-t];if(w)W[s].push([t,w])}}
  return {W,H2,H3};
 }
 let checkedRank=0,checkedParents=0,eligibleChecks=0,disjointChecks=0;
 for(let r=3;r<=8;r++){
  const {W,H2,H3}=coeff(r),f=[1n];for(let i=1;i<=r+1;i++)f.push(f[i-1]*BigInt(i));let A=new Map(),B2=Array(r+1).fill(0n),B3=B2.slice();
  function del(b){return b.flatMap((v,i)=>v?[[...b.slice(0,i),v-1,...b.slice(i+1)]]:[])}
  function rec(n,left,a){if(left>1){for(let i=0;i<=n;i++)rec(n-i,left-1,[...a,i]);return}
   a=[...a,n];let pos=a.filter(x=>x),s=pos.length,t=pos.filter(x=>x===1).length,size=pos.reduce((a,b)=>a+b,0),w=f[size]/a.reduce((u,v)=>u*f[v],1n);
   if(size===r+1){checkedParents++;if(t===0){let mn=Math.min(...pos);(mn===2?B2:B3)[s]+=w*BigInt(mn)}return}
   checkedRank++;let key=s+","+t;A.set(key,(A.get(key)||0n)+w);
   let parents=a.map((v,i)=>({i,b:a.map((x,j)=>x+Number(i===j))})),eligible=parents.filter(({i,b})=>!b.includes(1)&&a[i]>0&&b[i]===Math.min(...b.filter(x=>x>0)));
   if(eligible.length>1||eligible.some(()=>t>1))throw Error("eligible uniqueness");eligibleChecks+=eligible.length;
   let seen=new Set();for(let {b} of [...parents.filter(({i})=>a[i]===0),...eligible]){
    for(let c of del(b)){let k=c.join(",");if(k===a.join(","))continue;if(seen.has(k))throw Error("noncentral overlap");seen.add(k);disjointChecks++}
   }
  }
  rec(r,r,[]);rec(r+1,r,[]);for(let s=1;s<=r;s++){for(let [t,w] of W[s])if(A.get(s+","+t)!==w)throw Error("W");if(B2[s]!==H2[s]||B3[s]!==H3[s])throw Error("H split")}
 }
 const results=[];
 for(let ix=0;ix<cases.length;ix++){
  const [r,,,,p0]=cases[ix],q=r,n=r+1,{W,H2,H3}=coeff(r),total=BigInt(r)**BigInt(r),den=BigInt(n)*total*S;
  if(W.flat().reduce((a,[t,w])=>a+w,0n)!==total)throw Error("mass");
  const approxW=W.map(a=>a.map(([t,w])=>[t,Number(w)/Number(total),Array.from({length:L},(_,l)=>(((l+1)/L)**(t+1)-(l/L)**(t+1))*L/(t+1))]));
  let hh2=H2.map(w=>Number(w)/Number(total)/n),hh3=H3.map(w=>Number(w)/Number(total)/n);
  let p=[0,...p0,0];
  function part(s){if(s<1||s>r)return 0;let a=p[s]/1000,b=p[s+1]/1000,m=q-s,out=0;
   for(let [t,w,av] of approxW[s]){let v=(1-a)**t*(1-b)**(s-t),F=0;for(let z of av)F+=1-(1-v*z)**m;out+=w*(a+(1-a)*F/L)}
   if(hh2[s]||hh3[s]){let v0=(1-b)**s,v1=(1-a)*(1-b)**(s-1),surv=0;for(let j=0;j<=m;j++)surv+=(1-v1)**j;out+=(1-a)**s*(hh2[s]*surv/(m+1)+hh3[s]*(1-v0)**m)}
   return out;
  }
  function exact(pp,overlap){let p=pp.map(BigInt),num=0n;
   function upPow(a,k){let u=S;for(let j=0;j<k;j++)u=ceil(u*a,S);return u}
   for(let s=1;s<=r;s++){
    let ps=p[s],m=r-s;
    for(let [t,w] of W[s]){let v=(P-ps)**BigInt(t)*(P-p[s+1])**BigInt(s-t),vd=P**BigInt(s),repair=0n;
     if(m)for(let l=0;l<L;l++){let a=BigInt(l+1),e=BigInt(t+1),av=a**e-(a-1n)**e,ad=BigInt(t+1)*BigInt(L)**BigInt(t);let vu=ceil(S*v*av,vd*ad),surv=S;for(let j=0;j<m;j++)surv=surv*(S-vu)/S;repair+=S-surv}
     repair=ceil(repair,BigInt(L));num+=BigInt(n)*w*(ps*S/P+ceil((P-ps)*repair,P));
    }
    if(H2[s]||H3[s]){
     let base=ceil(S*(P-ps)**BigInt(s),P**BigInt(s)),surv0=S,surv1=S;
     if(overlap){let vd=P**BigInt(s),v0=(P-p[s+1])**BigInt(s),v1=(P-ps)*(P-p[s+1])**BigInt(s-1),z0=S-S*v0/vd,z1=S-S*v1/vd;
      surv0=upPow(z0,m);let u=S,sum=S;for(let j=1;j<=m;j++){u=ceil(u*z1,S);sum+=u}surv1=ceil(sum,BigInt(m+1));
     }
     num+=H2[s]*ceil(base*surv1,S)+H3[s]*ceil(base*surv0,S);
    }
   }
   return {num:num.toString(),den:den.toString(),lower:Number((den-num)*1000000000n/den)};
  }
  let unchanged=exact(p,true),baseline=exact(p,false);if(baseline.lower!==previous[ix]||unchanged.lower<baseline.lower)throw Error("baseline mismatch");
  for(let sweep=0;sweep<5;sweep++)for(let k=1;k<=r;k++){
   let s=sweep%2?k:r+1-k,old=p[s],best=old,bestCost=part(s-1)+part(s);
   let candidates=new Set([old,0,1000]);for(let d=-100;d<=100;d+=10)candidates.add(Math.max(0,Math.min(1000,old+d)));for(let trial of candidates){p[s]=trial;let c=part(s-1)+part(s);if(c<bestCost){best=trial;bestCost=c}}
   let center=best;for(let d=-9;d<=9;d++){p[s]=Math.max(0,Math.min(1000,center+d));let c=part(s-1)+part(s);if(c<bestCost){best=p[s];bestCost=c}}p[s]=best;
  }
  let improved=exact(p,true);if(improved.lower<unchanged.lower){p=[0,...p0,0];improved=unchanged}
  results.push({r,previous:baseline.lower,overlapOnly:unchanged.lower,lower:improved.lower,probabilities:p.slice(1,-1),upperNumerator:improved.num,upperDenominator:improved.den,coefficientRows:W.flat().length});
 }
 return {checkedRank,checkedParents,eligibleChecks,disjointChecks,bins:L,scale:S.toString(),results};
}
console.log(JSON.stringify(replay(cases,previous),null,2));
