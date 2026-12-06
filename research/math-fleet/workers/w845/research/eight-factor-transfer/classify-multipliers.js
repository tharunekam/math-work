"use strict";
function classify(q){
 const T=q.period,c=Array.from(q.product_period,z=>z==="+"?1:z==="-"?-1:0),m=36;if(T!==3360||c.length!==T||c.slice(T-35).some(x=>x!==0)||c[T-36]===0)throw Error("control degree");
 const cor=Array.from({length:m},(_,k)=>BigInt(c.reduce((s,v,i)=>s+(i>=k?v*c[i-k]:0),0)));
 const S=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>cor[Math.abs(i-j)])),states=[];let previous=1n;
 for(let i=0;i<m;i++){const pivot=S[i][i];if(pivot<=0n)throw Error("nonpositive pivot");states.push({pivot,den:pivot*previous,col:S.map(r=>r[i])});for(let j=i+1;j<m;j++)for(let k=j;k<m;k++){let z=pivot*S[j][k]-S[j][i]*S[k][i];if(z%previous)throw Error("inexact Bareiss");S[j][k]=S[k][j]=z/previous;}previous=pivot;}
 function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}let scale=1n;for(let s of states)scale=scale/gcd(scale,s.den)*s.den;for(let s of states)s.weight=scale/s.den;
 const rr=new Array(m).fill(0n),accepted=[];let nodes=0,tested=0;function dfs(i,rem){nodes++;if(i<0){tested++;const r=rr.map(Number),v=new Int32Array(T+m-1);for(let j=0;j<m;j++)if(r[j])for(let k=0;k<T;k++)v[j+k]+=r[j]*c[k];if(v.every(t=>Math.abs(t)<=1))accepted.push(r);return;}const s=states[i];let off=0n;for(let j=i+1;j<m;j++)off+=s.col[j]*rr[j];let near=(-off)/s.pivot;if(-off<0n&&(-off)%s.pivot!==0n)near--;for(let dir of [-1n,1n])for(let t=dir<0n?near:near+1n;;t+=dir){let v=off+s.pivot*t,loss=s.weight*v*v;if(loss>rem)break;rr[i]=t;dfs(i-1,rem-loss);}}
 dfs(m-1,BigInt(T)*scale);
 const expected=new Set([new Array(m).fill(0).join(",")]);for(let j=0;j<m;j++)for(let s of [-1,1]){let r=new Array(m).fill(0);r[j]=s;expected.add(r.join(","));}let D=[1];for(let w=2;w<=8;w++){let a=[...D,...Array(w).fill(0)],s=q.geometric_sign_by_weight_2_through_8[w-2];for(let i=0;i<D.length;i++)a[i+w]-=s*D[i];D=a;}expected.add(D.join(","));expected.add(D.map(v=>-v).join(","));
 if(expected.size!==75||accepted.length!==75||accepted.some(r=>!expected.has(r.join(","))))throw Error("multiplier classification");
 return{basis:m,energy_limit:T,search_nodes:nodes,integer_vectors_in_ellipsoid:tested,valid_multipliers:accepted.length};
}
if(typeof require!=="undefined"&&require.main===module){console.log(JSON.stringify(classify(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")))));}