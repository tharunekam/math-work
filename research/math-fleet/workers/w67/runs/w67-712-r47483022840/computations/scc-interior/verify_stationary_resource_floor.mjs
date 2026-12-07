import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
const files=[["one-side-three-charts.json","31b5e491652913b48206a5b24c5cb9c5fe3242c1"],["one-side-three-receipt.json","f42748b924a3816e06728a758c16b838586a1e71"],["verify_one_side_three.mjs","812233fdb062aa9d790d78a2bec01fd69488a807"]];
for(const [name,sha] of files){const b=readFileSync(new URL(name,import.meta.url));const have=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");if(have!==sha)throw Error("source pin: "+name);}
const old=JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL("verify_one_side_three.mjs",import.meta.url))],{encoding:"utf8"}));
if(JSON.stringify(old)!==JSON.stringify(JSON.parse(readFileSync(new URL("one-side-three-receipt.json",import.meta.url),"utf8")))||old.global_polynomial_lower_bound!==228)throw Error("one-side Bernstein replay");
function checkRatio(pack){const choose=(n,k)=>{let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a;};
const poly=[];for(const [p,u] of [[0,1],[1,4],[2,4]])for(const [q,v] of [[0,1],[1,1]])for(const [i,j,k,w] of [[0,0,0,5],[1,0,0,8],[0,1,0,-1],[1,1,0,2],[0,0,1,-2],[0,1,1,2]])poly.push([p+i,q+j,k,72*u*v*w]);
let mn=null,nn=0;const charts=[];const cmp=(x,y)=>x[0]*y[1]<y[0]*x[1];for(const arr of [pack.lower_half,pack.upper_half]){let idx=0;const diff=[];for(let i=0;i<=5;i++)for(let j=0;j<=4;j++)for(let k=0;k<=2;k++)for(let l=0;l<=3;l++){
 const D=poly.reduce((a,[p,q,r,c])=>{if(i<p||j<q||l<r)return a;const dn=choose(5,p)*choose(4,q)*choose(3,r),num=2880*c*choose(i,p)*choose(j,q)*choose(l,r);if(num%dn)throw Error("coefficient denominator");return a+num/dn;},0);
 diff.push(100n*BigInt(arr[idx])-33n*BigInt(D));if(D<=0)throw Error("denominator control");const g=[BigInt(arr[idx++]),BigInt(D)];if(!mn||cmp(g,mn))mn=g;nn++;}charts.push(diff);}
const E=[5,4,2,3],str=[60,12,4,1];
 function cast(x,axis){const n=E[axis],d=str[axis],left=x.slice(),right=x.slice();for(let i=0;i<x.length;i++){if(Math.floor(i/d)%(n+1))continue;let a=Array.from({length:n+1},(_,j)=>x[i+j*d]);for(let j=0;j<=n;j++){const sc=1n<<BigInt(n-j);left[i+j*d]=a[0]*sc;right[i+(n-j)*d]=a[a.length-1]*sc;a=a.slice(0,-1).map((v,k)=>v+a[k+1]);}}return[left,right];}
 let nodes=0,leaves=0,depth=0;const lower=x=>x.reduce((a,b)=>a<b?a:b);
 function visit(x,d){nodes++;depth=Math.max(depth,d);if(lower(x)>0n){leaves++;return;}if(d>=20)throw Error("unclosed coefficient chart");const splits=[0,1,2,3].map(i=>cast(x,i)),qual=splits.map((p,i)=>{const z=lower([lower(p[0]),lower(p[1])]);return z*(1n<<BigInt(5-E[i]));});let choice=0;for(let i=1;i<4;i++)if(qual[i]>qual[choice])choice=i;for(const c of splits[choice])visit(c,d+1);}
 for(const c of charts)visit(c,0);return {minimumOriginalRatio:mn.map(String),rawComparisons:nn,subdivisionNodes:nodes,positiveLeaves:leaves,maxDepth:depth,positiveRatio:"33/100"};}
function verify(){
const gcd=(a,b)=>{if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a;};
function f(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denominator");const g=gcd(n,d);return[n/g,d/g];}
const add=(a,b)=>f(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>f(a[0]*b[1]-a[1]*b[0],a[1]*b[1]),mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),div=(a,b)=>f(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),sc=(n,a)=>mul(f(n),a),gt=(a,b)=>a[0]*b[1]>a[1]*b[0];
let grids=0,minGap=null;const one=f(1),goal=f(33,100);
for(let ia=0;ia<=8;ia++)for(let iz=1;iz<=8;iz++)for(let ik=0;ik<=6;ik++)for(let ix=0;ix<=4;ix++)for(let iy=0;iy<=4;iy++){
 const a=f(4+ia,4),z=f(iz,16),k=f(6+ik,18),x=mul(sub(sc(2,k),f(2,3)),f(ix,4)),y=mul(sub(f(4,3),sc(2,k)),f(iy,4));
 const za=mul(k,z),DA=mul(x,z),DB=mul(y,z),L=add(sub(one,z),div(mul(z,sub(add(one,mul(sub(a,f(2)),k)),y)),a));
 const term=div(mul(sc(9,mul(a,sub(a,one))),sub(DA,div(sq(DA),za))),sc(8,L));
 const gap=sub(add(sub(add(sc(4,sq(L)),sc(2,sq(za))),add(sc(2,z),mul(sub(sc(2,a),f(3)),DA))),sc(3,DB)),term);
 if(!gt(gap,goal))throw Error("row gap sign");if(!minGap||gt(minGap,gap))minGap=gap;grids++;
}
const bd=checkRatio(JSON.parse(readFileSync(new URL("one-side-three-charts.json",import.meta.url),"utf8")));
if(bd.positiveRatio!=="33/100"||78800n>=33n*2400n||8*(9+48+32)+48+12+16!==788)throw Error("transfer constants");
return {pinnedBernsteinNodes:720,...bd,pseudoMassChecks:grids,gridMinimum:minGap.map(String),uniformMargin:"33/100",trimError:"(194/alpha+12)W",resourceFloor:"33 alpha/(19400+1200 alpha) > 1/2400"};
}
console.log(JSON.stringify(verify(),null,2));
