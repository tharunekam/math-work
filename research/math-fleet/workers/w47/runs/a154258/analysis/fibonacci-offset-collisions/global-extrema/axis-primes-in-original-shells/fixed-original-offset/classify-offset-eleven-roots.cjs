function classify11Roots(N){
 const comp=new Uint8Array(N+4),pr=[];for(let i=2;i<comp.length;i++)if(!comp[i]){pr.push(i);if(i*i<comp.length)for(let k=i*i;k<comp.length;k+=i)comp[k]=1}
 const roots=pr.filter(m=>m>=23&&m<=N),tot=roots.length,flags=new Uint8Array(tot),winner=new Array(tot).fill(0),cols=[],f=[0,1];
 while(f.at(-1)<3*(N*N+11))f.push(f.at(-1)+f.at(-2));const axisV=new Set([5,7,9,35,65]);
 for(let s=3;f[s]+9<=N*N+8;s+=3)axisV.add(f[s]+9);for(let t=2;f[t]**2+2<=N*N+8;t++)if(t%3)axisV.add(f[t]**2+2);axisV.delete(11);
 function pow(x,e,q){let y=1;while(e){if(e%2)y=y*x%q;x=x*x%q;e=Math.floor(e/2)}return y}
 function sqrt(a,q){if(a===0)return 0;if(pow(a,(q-1)/2,q)!==1)return -1;if(q%4===3)return pow(a,(q+1)/4,q);
 let e=q-1,s=0;while(e%2===0){s++;e/=2}let z=2;while(pow(z,(q-1)/2,q)!==q-1)z++;let c=pow(z,e,q),r=pow(a,(e+1)/2,q),t=pow(a,e,q);
 while(t!==1){let i=1,v=t*t%q;while(v!==1){v=v*v%q;i++}const b=pow(c,2**(s-i-1),q);r=r*b%q;c=b*b%q;t=t*c%q;s=i}return r}
 const marker=new Uint8Array(N+1);
 for(const v of [...axisV].sort((a,b)=>a-b)){const delta=11-v;marker.fill(0);let proofDivisions=0,quadraticClasses=0,actual=0,eligible=0;
   for(const q of pr){if(q===2)continue;if(q*q>N*N+delta)break;const h=(((-delta)%q)+q)%q,g=sqrt(h,q);if(g<0)continue;
    if(g*g%q!==h)throw Error("quadratic root");const rs=g?[g,q-g]:[0];quadraticClasses+=rs.length;for(const t of rs)for(let m=t;m<=N;m+=q){
      const n=m*m+delta;if(n>q){if(n%q!==0)throw Error("false divisor");marker[m]=1;proofDivisions++}}
   }
   for(let i=0;i<tot;i++){const m=roots[i],p=m*m+delta;if(p<3)continue;eligible++;if(!marker[m]){actual++;flags[i]++;if(!winner[i])winner[i]=v;}}
   cols.push({v,delta,eligible,prime_residuals:actual,verified_divisions:proofDivisions,quadratic_classes:quadraticClasses});
 }
 const alts=[];for(let j=2;f[j]**2<N*N+8;j++)for(let i=2;f[i]+f[j]**2<=N*N+8;i++){const v=f[i]+f[j]**2;if(v%2!==1||axisV.has(v)||v===11)continue;alts.push([v,i,j])}alts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
 let missing=[],hist={},deg={},need=[];const trueByDivision=(p)=>{for(const d of pr){if(d*d>p)break;if(p%d===0)return false}return p>=2};
 for(let ix=0;ix<tot;ix++){const m=roots[ix],count=flags[ix];hist[count]=(hist[count]||0)+1;const cls=m%85;deg[cls]??=[0,0];deg[cls][0]++;
  if(!count){deg[cls][1]++;let hit=null;for(const [v,s,t]of alts){const p=m*m+11-v;if(p<3)break;if(trueByDivision(p)){hit=[m,p,s,t];break}}
    if(hit)need.push(hit);else missing.push(m);}
 }
 return {N,prime_roots:tot,shell_offset:11,axis_menu:cols,histogram:hist,classes_mod_85:deg,forced:need.length+missing.length,complete_nonaxis_prime_witnesses:need,missing,axis_coverage:roots.map((m,j)=>[m,flags[j],winner[j]]),exit:0}
}
if(require.main===module) console.log(JSON.stringify(classify11Roots(Number(process.argv[2]||1000000))));
module.exports={classify11Roots};
