import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
const prior=new URL("verify_stationary_resource_floor.mjs",import.meta.url),bytes=readFileSync(prior);
if(createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex")!=="e18e725caa27f69bb17c56a21eb2c297aebd5943")throw Error("first margin verifier pin");
const old=JSON.parse(execFileSync(process.execPath,[fileURLToPath(prior)],{encoding:"utf8"}));if(old.uniformMargin!=="33/100")throw Error("uniform margin dependency");
function verify(){
const sum=(a,f)=>a.reduce((v,x,i)=>v+f(x,i),0);
let cases=0,eligible=0,strict=0;
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(const seed of [0,1]){
 const p=Array.from({length:n},(_,i)=>1+(i+seed)%3), q=Array.from({length:m},(_,j)=>1+(2*j+seed)%3),w=[...p,...q],B=sum(q,v=>v);
 const X=p.map((_,i)=>q.map((_,j)=>(mask>>(i*m+j))&1)),faces=new Map();
 for(let i=0;i<n;i++)for(let k=0;k<i;k++)for(let j=0;j<m;j++)for(let l=0;l<j;l++)if(X[i][j]===X[k][l]&&X[i][l]===X[k][j]&&X[i][j]!==X[i][l]){const a=[k,i,n+l,n+j],drop=(mask+i+j+seed)%4,ff=a.filter((_,k)=>k!==drop);faces.set(ff.join(),ff);}
 for(const t of [1,2,3]){const alpha=B-t;if(alpha<=0)continue;
 function calc(W){const U=w.map((_,v)=>v<n?sum(q,(a,j)=>X[v][j]*W[n+j]):sum(p,(a,i)=>(1-X[i][v-n])*W[i])),r=U.map(x=>Math.max(0,t-x)),e=U.map(x=>Math.max(0,x-t)),I=w.map((_,v)=>v<n?sum(q,(a,j)=>(1-X[v][j])*W[n+j]*r[n+j]):sum(p,(a,i)=>X[i][v-n]*W[i]*r[i])),M=w.map(()=>0);for(const [i,j,k] of faces.values()){M[i]+=W[j]*W[k];M[j]+=W[i]*W[k];M[k]+=W[i]*W[j];}return {U,r,e,I,M};}
 const o=calc(w),gone=p.map((_,i)=>3*o.e[i]>=2*alpha),W=w.map((v,i)=>i<n&&gone[i]?0:v),z=calc(W),ZB=sum(q,(v,j)=>v*o.r[n+j]),tp=sum(p,(v,i)=>W[i]*z.e[i]),ep2=sum(p,(v,i)=>W[i]*z.e[i]**2),eps=sum(p,(v,i)=>gone[i]?v*(B-o.U[i]):0),hi=sum(p,(v,i)=>gone[i]?v*o.e[i]*(B-o.U[i]):0),lo=sum(p,(v,i)=>gone[i]?0:v*o.e[i]*(B-o.U[i]));
 if(2*alpha*eps>3*hi||alpha*tp>3*lo||ep2>2*lo)throw Error("disjoint resource");
 const target=8*sum(W,(v,i)=>v*z.e[i]*z.M[i]),correct=6*(ZB*tp+sum(q,(v,j)=>v*z.e[n+j]*z.I[n+j])),err=sum(W,(v,i)=>v*z.e[i]*Math.max(0,8*o.M[i]-6*o.I[i]));
 if(target>correct+err)throw Error("monotone stationary charge");if(!err)eligible++;if(target<correct+err)strict++;cases++;
 }}
for(let i=0;i<=200;i++){const a=100+i;if((a-300)*(9*a*a-200*a-30000)>0)throw Error("row factor");}
return {tested:cases,zeroOriginalError:eligible,strictChargeChecks:strict,highPrice:"32/alpha",lowPrice:"9/alpha+12",uniformFloor:"alpha/100"};

}
console.log(JSON.stringify(verify(),null,2));
