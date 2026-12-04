function cyclotomicCubeDiagnostic(N) {
 const memo=new Map();
 const trim=a=>{while(a.length>1&&a[a.length-1]===0)a.pop();return a;};
 function divide(a,b){a=a.slice();const q=Array(Math.max(1,a.length-b.length+1)).fill(0);for(let k=a.length-b.length;k>=0;k--){const c=a[k+b.length-1];q[k]=c;for(let j=0;j<b.length;j++)a[k+j]-=c*b[j];}if(a.some(x=>x!==0))throw new Error("Inexact cyclotomic division");return trim(q);}
 function phi(n){if(memo.has(n))return memo.get(n);let p=Array(n+1).fill(0);p[0]=-1;p[n]=1;for(let d=1;d<n;d++)if(n%d===0)p=divide(p,phi(d));memo.set(n,p);return p;}
 const f=phi(N),d=f.length-1;
 if(d>12)throw new Error("dimension limit");
 const powers=[];let p=Array(d).fill(0);p[0]=1;
 for(let k=0;k<N;k++){powers.push(p.slice());const high=p[d-1];p=[0,...p.slice(0,d-1)];for(let j=0;j<d;j++)p[j]-=high*f[j];}
 if(p.some((v,i)=>v!==(i===0?1:0)))throw new Error("root order relation failed");
 const traces=Array.from({length:d},(_,k)=>powers[k].map((v,i)=>v+powers[(N-k)%N][i]));
 const c=Array(d).fill(-1);c[0]=1;
 const palette=new Set(),labels=3**(d-1);
 for(let label=0;label<labels;label++){
   let rest=label;for(let j=1;j<d;j++){c[j]=(rest%3)-1;rest=Math.floor(rest/3);}
   const out=Array(d).fill(0);out[0]=c.reduce((s,x)=>s+x*x,0);
   for(let k=1;k<d;k++){let corr=0;for(let j=0;j+k<d;j++)corr+=c[j]*c[j+k];if(corr!==0)for(let j=0;j<d;j++)out[j]+=corr*traces[k][j];}
   if(out.every(v=>v===0))throw new Error("unexpected zero norm");
   palette.add(out.join(","));
 }
 const n=2**(d-1);
 return{N,degree:d,cyclotomic_polynomial:f,points_per_color:n,cross_difference_vectors:labels,distinct_squared_distances:palette.size,palette_over_n:palette.size/n,palette_over_grid_scale:palette.size*Math.sqrt(Math.log(n))/n};
}

const orders=[3,4,5,8,12,7,9,15,16,20,24,13,21,36];
console.log(JSON.stringify(orders.map(cyclotomicCubeDiagnostic),null,2));
