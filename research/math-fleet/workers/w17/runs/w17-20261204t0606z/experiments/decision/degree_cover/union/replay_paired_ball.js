#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function verifyGapPairBall(){
 const D=9309000n,a=[188383,0,288578,297887,0,252342,1153316,0,1092157,1356910,848323,1125389,305992,1227788,0,1171935].map(BigInt),V=Array.from({length:16},(_,i)=>i),A=27140,B=38330,R=7n,L=80n;
 const ck=(h,m)=>{if(!h)throw Error(m)},sum=x=>x.reduce((s,y)=>s+y,0n);
 ck(sum(a)===D&&a[9]*32100n===4679n*D&&(A&B)===0,"mean or disjointness");
 const nb=V.map(i=>V.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),edge=V.flatMap(i=>V.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));ck(edge.length===41&&edge.every(([i,j])=>(nb[i]&nb[j])===0),"literal graph triangle-free");
 const checkCut=S=>{const m=sum(a.filter((x,i)=>(S>>i)&1)),d=V.map(i=>sum(V.filter(j=>literalAdj(i,j)&&!((S>>i^S>>j)&1)).map(j=>a[j])));const q=sum(a.map((x,i)=>x*d[i])),hi=d.reduce((s,x)=>x>s?x:s),lo=d.reduce((s,x)=>x<s?x:s);
 const lightNum=D*L-2n*L*m-R*D;ck(lightNum>=0n,"mass after transport");
 const upper=4n*L*L*q+4n*L*R*D*(hi-lo)+R*R*D*D,den=4n*L*L*D*D,slack=2n*den-25n*upper;ck(slack>0n,"L1 cost inequality");
 return{mask:S,mask_weight_numerator:m,P0_numerator:q,monochrome_degree_range:[lo,hi],light_slack_over_2LD:lightNum,upper_P0:[upper,den],sparse_slack_over_25_den:slack};};
 const I=10757,j=6,mi=sum(a.filter((x,k)=>I>>k&1)),r=D/2n-mi;ck(!(I>>j&1)&&0n<=r&&r<=a[j],"ordinary half");
 const x=a.map((v,k)=>(I>>k&1)?v:k===j?r:0n),Q=w=>sum(edge.map(([i,j])=>2n*w[i]*w[j])),q1=Q(x),q2=Q(a.map((v,k)=>v-x[k]));ck(25n*(q1+q2)<2n*D*D,"center sparse pair");
 return{weights:a,denominator:D,l1_radius:[R,L],cuts:[checkCut(A),checkCut(B)],center_mask:{I,j,pivot_amount:r,Q_numerators:[q1,q2],denominator:D*D},scope:"All normalized nonnegative weights at L1 distance <=7/80 from the given mean; excludes hobs on the full ball. No claim about the remaining domain."};}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verifyGapPairBall(),(_,v)=>typeof v==="bigint"?v.toString():v,2));
