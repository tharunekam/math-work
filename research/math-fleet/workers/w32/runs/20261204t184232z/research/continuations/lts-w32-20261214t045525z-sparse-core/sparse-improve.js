// node sparse-improve.js sparse-results.json annular-results.json
const fs=require('fs');
function improve(rows,old){
 let rng=459017; function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng*n/4294967296)}
 function norm(z){return z[0]*z[0]-z[0]*z[1]+z[1]*z[1]}
 function d(a,b){let u=2*(a[0]-b[0])-(a[1]-b[1]),v=a[1]-b[1];return (u*u+3*v*v)/4}
 function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
 let out=[];
 for(let row of rows){
   let W=old[row.source_index].coordinates.filter(z=>norm(z)>1),N=W.length, m=new Map([...row.A.map(z=>[z.join(","),0]),...row.B.map(z=>[z.join(","),1])]);
   let color=Int8Array.from(W,z=>m.get(z.join(","))??2);
   let matrix=new Int32Array(N*N), max=0;
   for(let i=0;i<N;i++)for(let j=0;j<i;j++){let l=d(W[i],W[j]);matrix[i*N+j]=matrix[j*N+i]=l;max=Math.max(max,l)}
   let C=new Int32Array(max+1);
   for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(color[i]+color[j]===1)C[matrix[i*N+j]]++;
   let score=row.K, min=score,best=color.slice(), accepted=0, strict=0, trials=N>500?16000:22000;
   const delta=new Int32Array(max+1),stamp=new Int32Array(max+1);
   for(let t=1;t<=trials;t++){
     let i=rand(N),j=rand(N),a=color[i],b=color[j];if(i===j||a===b)continue;
     let touched=[];
     function add(l,x){if(stamp[l]!==t){stamp[l]=t;delta[l]=0;touched.push(l)}delta[l]+=x}
     for(let k=0;k<N;k++)if(k!==i&&k!==j&&color[k]<2){
       let q=color[k],u=matrix[i*N+k],v=matrix[j*N+k];if(a+q===1)add(u,-1);if(b+q===1)add(v,-1);if(b+q===1)add(u,1);if(a+q===1)add(v,1)
     }
     let step=0;for(let l of touched){if(C[l]+delta[l]<0)throw Error("negative");step+=Number(C[l]+delta[l]>0)-Number(C[l]>0)}
     // small temporary uphill allowance in first 80%; retain exact best.
     let temperature= t<0.4*trials?0.45:t<0.8*trials?0.18:0;
     if(step<=0||(temperature>0&&step===1&&rand(10000)<10000*temperature)){color[i]=b;color[j]=a;for(let l of touched)C[l]+=delta[l];score+=step;accepted++;if(score<min){min=score;best=color.slice();strict++}}
   }
   let A=W.filter((z,i)=>best[i]===0),B=W.filter((z,i)=>best[i]===1),S=new Set();for(let a of A)for(let b of B)S.add(d(a,b));let palette=[...S].sort((a,b)=>a-b);
   if(A.length!==row.n||B.length!==row.n||palette.length!==min)throw Error("verification mismatch");
   out.push({...row,first_pass:row.K,K:min,A,B,palette,gcd:palette.reduce(gcd,0),second_pass:{trials,accepted,strict}});
 }
 return out
}
console.log(JSON.stringify(improve(JSON.parse(fs.readFileSync(process.argv[2])),JSON.parse(fs.readFileSync(process.argv[3]))),null,2));
