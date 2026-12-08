// Exact finite checks of SharpPrimePowerCyclicMatching.md. No Lean verdict.
"use strict";
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)};
const mod=(x,m)=>((x%m)+m)%m;
function pp(m){for(let p=2;p<=m;p++)if(m%p===0){let a=0,n=m;while(n%p===0){n/=p;a++}return n===1?[p,a]:null}return null}
function threshold(m){const [p,a]=pp(m);return p===2?(a<=2?m/2:3*m/4):(m+m/p)/2}
function phi(m){let n=0;for(let i=0;i<m;i++)if(gcd(i,m)===1)n++;return n}
function assert(ok,msg){if(!ok)throw Error(msg)}
const counts={scope:"Exact finite arithmetic checks, not Lean or stock acceptance",exhaustiveModuli:0,exhaustiveSupports:0,extraLengthSupportPairs:0,actualDirectionChecks:0,fullRowPositiveSupports:0,missingSubgroupChecks:0,unitDifferenceChecks:0,unitFibreExclusionChecks:0,primePowerSharpWitnesses:0,compositeMissingSubgroupChecks:0,randomSupports:0,positiveRandomLemmaChecks:0,negativeControls:0,failures:0};
function masks(m,k){const out=[];for(let d=1;d<m;d++){const q=new Set();for(let a=0;a<m;a++){let mask=0;for(let i=0;i<k;i++)mask|=1<<((a+i*d)%m);q.add(mask)}out.push([...q])}return out}
function actualSmall(m,k,A,pre){const good=[];for(let d=1;d<m;d++){counts.actualDirectionChecks++;if(pre[d-1].some(row=>(row&A)===row))good.push(d)}return good}
function actualLarge(m,k,A){const good=[];for(let d=1;d<m;d++){counts.actualDirectionChecks++;const g=gcd(d,m),t=m/g;let yes=false;for(let r=0;r<g&&!yes;r++){let run=0;for(let i=0;i<2*t;i++){if(A[(r+i*d)%m])run++;else run=0;if(run>=Math.min(k,t)){yes=true;break}}}if(yes)good.push(d)}return good}
function missingAudit(m,k,B,good,random=false){
 if(B.length<2||k>=m)return;
 const units=good.filter(d=>gcd(d,m)===1);
 if(!units.length)return;
 counts.fullRowPositiveSupports++;
 let g=m;for(const b of B)g=gcd(g,b-B[0]);const t=m/g;
 const power=pp(t);if(!power)return;
 const [p]=power,L=Math.floor((m-k-1)/g),j=p===2?(t===2?1:t/2-1):(t-1)/2;
 if(!(L<j&&j<=t/2))return;
 counts.missingSubgroupChecks++;
 if(!pp(m))counts.compositeMissingSubgroupChecks++;
 if(random)counts.positiveRandomLemmaChecks++;
 const diff=new Set();
 for(const b of B)for(const c of B){const z=mod(b-c,m);assert(z%g===0,"difference divisibility");const delta=z/g;if(gcd(delta,t)===1)diff.add(delta)}
 assert(diff.size>=B.length-1,"unit difference inequality");counts.unitDifferenceChecks++;
 const goodSet=new Set(good),ratio=phi(m)/phi(t);assert(Number.isInteger(ratio),"unit reduction fibre");
 for(const delta of diff){let hits=0;for(let d=1;d<m;d++)if(gcd(d,m)===1&&mod(j*d,t)===delta){hits++;assert(!goodSet.has(d),"forbidden full direction eligible");counts.unitFibreExclusionChecks++}assert(hits===ratio,"unit fibre cardinality")}
 assert(phi(m)-units.length>=ratio*(B.length-1),"excluded direction lower bound");
 assert(good.length<=m-B.length,"mixed Hall cardinality");
}
function checkSmall(m,k,extra){const pre=masks(m,k);for(let A=0;A<(1<<m);A++){
 if(extra)counts.extraLengthSupportPairs++;else counts.exhaustiveSupports++;
 const B=[];for(let x=0;x<m;x++)if(!(A&(1<<x)))B.push(x);
 const good=actualSmall(m,k,A,pre);
 if(pp(m)&&k>=threshold(m))assert(good.length<=m-B.length,"prime power threshold failure");
 missingAudit(m,k,B,good);
}}
for(let m=2;m<=17;m++){counts.exhaustiveModuli++;checkSmall(m,pp(m)?threshold(m):Math.ceil(3*m/4),false);if(m<=10)for(let k=1;k<m;k++)if(k!==(pp(m)?threshold(m):Math.ceil(3*m/4)))checkSmall(m,k,true)}
let seed=0x711c9;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
const powers=[2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,121,125,128,243,256,343];
for(const m of powers){
 const k=threshold(m);if(k>1){let B;const [p,a]=pp(m);if(m===4)B=[1,2,3];else B=[0,p===2?m/4:m/p];const A=Array(m).fill(true);for(const b of B)A[b]=false;const good=actualLarge(m,k-1,A);assert(good.length===m-1&&good.length>m-B.length,"sharp lower witness");counts.primePowerSharpWitnesses++}
 for(let q=0;q<12;q++){const A=Array.from({length:m},()=>rand(100)<(q%2?72:35));const good=actualLarge(m,k,A);const B=[];for(let x=0;x<m;x++)if(!A[x])B.push(x);assert(good.length<=m-B.length,"random upper");missingAudit(m,k,B,good,true);counts.randomSupports++}
}
// Construct actual full-order rows with prime-power missing-difference subgroup in prime powers and mixed composite ambient moduli.
for(const m of [8,9,12,15,16,18,20,24,25,27,28,30,32,36,40,45,49,60,63,64,72,81,100,125,128,180,243,256]){
 const ts=[];for(let t=2;t<=m;t++)if(m%t===0&&pp(t))ts.push(t);
 for(const t of ts){const [p]=pp(t),g=m/t,j=p===2?(t===2?1:t/2-1):(t-1)/2;if(j<2)continue;
  for(let z=0;z<4;z++){const L=j-1,ell=g*L+1,k=m-ell;
   const us=[];for(let d=1;d<m;d++)if(gcd(d,m)===1)us.push(d);
   const d0=us[rand(us.length)],start=rand(m),Bset=new Set([start,mod(start+g*d0,m)]);
   for(let i=2;i<=L;i++)if(rand(3)===0)Bset.add(mod(start+i*g*d0,m));
   const B=[...Bset],A=Array(m).fill(true);for(const b of B)A[b]=false;
   const good=actualLarge(m,k,A);assert(good.includes(d0),"constructed full row missing");assert(good.length<=m-B.length,"constructed upper");missingAudit(m,k,B,good,true);counts.randomSupports++;
  }
 }
}
// M=15 is not a prime power: the prime half threshold is not valid for mixed orders.
{const m=15,A=Array(m).fill(true);A[0]=A[5]=false;assert(actualLarge(m,8,A).length===14,"composite negative control");counts.negativeControls++}
console.log(JSON.stringify(counts,null,2));
