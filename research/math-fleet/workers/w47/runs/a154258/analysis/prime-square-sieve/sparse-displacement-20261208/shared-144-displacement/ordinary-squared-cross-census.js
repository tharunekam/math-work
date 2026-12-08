function primeSieve(limit){
 const composite=new Uint8Array(limit+1);composite[0]=composite[1]=1;
 for(let p=2;p*p<=limit;p++)if(!composite[p])for(let j=p*p;j<=limit;j+=p)composite[j]=1;
 return composite;
}
function powSmall(x,e,p){
 let a=1;while(e>0){if(e%2===1)a=a*x%p;x=x*x%p;e=Math.floor(e/2)}return a;
}
function coupled(limit){
 if(!Number.isInteger(limit)||limit<200||limit>1000000)throw Error('certified integer-arithmetic range is 200..1000000');
 const C=primeSieve(limit+1),rem=new Float64Array(limit+1),omega=new Uint8Array(limit+1),sqFree=new Uint8Array(limit+1),least=new Float64Array(limit+1),orig=new Float64Array(limit+1);
 for(let m=5;m<=limit;m++)if(!C[m]){rem[m]=m*m+144;orig[m]=rem[m];sqFree[m]=1}
 let rootsModulo=0,removed=0;
 for(let q=5;q*q<=limit*limit+144;q+=4){
  if(C[q])continue;
  let g=2;while(powSmall(g,(q-1)/2,q)!==q-1)g++;
  const root=12*powSmall(g,(q-1)/4,q)%q;
  if(root===0||(root*root+144)%q!==0)throw Error('bad prime congruence');
  rootsModulo+=2;
  for(const start of [root,q-root])for(let m=start;m<=limit;m+=q){
   if(!rem[m])continue;
   let e=0;while(rem[m]%q===0){rem[m]/=q;e++}
   if(!e)throw Error("congruence arithmetic");removed+=e;
   if(!least[m])least[m]=q;omega[m]+=e;if(e>1)sqFree[m]=0;
  }
 }
 const f=[0,1];while(f[f.length-1]<=2*limit)f.push(f[f.length-1]+f[f.length-2]);
 const hist={},squarefreeHist={},hits=[],groups=[];let total=0,all=0,largest=null;
 for(let step=0;step<10;step++)groups.push({lo:step*100000+1,hi:(step+1)*100000,pair_primes:0,squarefree_P4:0,roots:0,witnessed_offsets:0});
 for(let m=5;m<=limit;m++)if(rem[m]){
  total++;let v=rem[m];
  if(v>1){
   if(v<=limit||v%4!==1||!Number.isSafeInteger(v)||orig[m]%v!==0)throw Error("residual divisor bound");
   omega[m]++;if(!least[m])least[m]=v;
  }
  let h=omega[m],g=groups[Math.floor((m-1)/100000)];g.roots++;hist[h]=(hist[h]||0)+1;
  if(sqFree[m]){squarefreeHist[h]=(squarefreeHist[h]||0)+1;if(h<=4)g.squarefree_P4++}
  if(h!==1)continue;
  if(least[m]!==m*m+144)throw Error('prime identity');
  g.pair_primes++;
  const shifts=new Map();
  const offer=(i,j,s,t)=>{
    const u=f[i]+f[j]**2;if(u>2*m)return;
    if(!(f[i]%2||f[j]%2)||!(f[s]%2||f[t]%2)||m*m+u!==least[m]+f[s]+f[t]**2)throw Error('incorrect original Sun witness');
    shifts.set(u,1);
  };
  for(let j=2;j<f.length&&f[j]*f[j]<=2*m;j++){offer(13,j,11,j);offer(14,j,13,j)}
  for(let i=2;i<f.length&&f[i]<=2*m;i++)offer(i,7,i,5);
  g.witnessed_offsets+=shifts.size;all+=shifts.size;
  hits.push([m,least[m],shifts.size]);largest=hits[hits.length-1];
 }
 return {scope:[5,limit],prime_roots:total,residual:"m^2+144",polynomial_roots_mod_small_primes:rootsModulo,prime_divisions:removed,omega_histogram:hist,squarefree_omega_histogram:squarefreeHist,number_of_prime_residuals:hits.length,all_verified_distinct_input_offsets_across_prime_roots:all,largest,groups:groups.filter(g=>g.roots),hits,exit:0};
}

console.log(JSON.stringify(coupled(1000000)));
