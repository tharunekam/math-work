function countProfiles(low,high){
 if(!Number.isInteger(low)||!Number.isInteger(high)||low<17||high<low||high>12000000)throw Error('range');
 const prime=new Uint8Array(high+1);prime.fill(1,2);
 for(let n=2;n*n<=high;n++)if(prime[n])for(let j=n*n;j<=high;j+=n)prime[j]=0;
 const ds=[8,24,54],flags=new Uint8Array(high-low+1);flags.fill(7);
 function pow(a,k,p){let r=1;while(k){if(k%2)r=r*a%p;a=a*a%p;k=Math.floor(k/2)}return r}
 function sqrt(a,p){a%=p;if(a===0||p===2)return a;
   if(pow(a,(p-1)/2,p)!==1)return -1;
   if(p%4===3)return pow(a,(p+1)/4,p);
   let t=p-1,e=0;while(t%2===0){e++;t/=2}
   let z=2;while(pow(z,(p-1)/2,p)!==p-1)z++;
   let c=pow(z,t,p),b=pow(a,t,p),x=pow(a,(t+1)/2,p);
   while(b!==1){let y=b,j=0;while(y!==1&&j<e){y=y*y%p;j++}if(j===e)throw Error('Tonelli');
     const v=pow(c,2**(e-j-1),p);x=x*v%p;c=v*v%p;b=b*c%p;e=j
   }return x
 }
 let testedSplits=0;
 for(let q=2;q<=high;q++)if(prime[q]){
   const a=sqrt(2,q),b=sqrt(6,q),roots=[a<0?-1:2*a%q,b<0?(q===2?-2:-1):2*b%q,b<0?(q===3?0:-1):3*b%q];
   for(let i=0;i<3;i++){let u=roots[i];if(ds[i]%q===0)u=0;
    if(u<0)continue;if((u*u-ds[i])%q!==0)throw Error('bad modular root');testedSplits++;
    for(const v of new Set([u,(q-u)%q])){let start=low+((v-low)%q+q)%q;
      for(let m=start;m<=high;m+=q)if(m*m-ds[i]!==q)flags[m-low]&=~(1<<i)}
   }
 }
 const counts=Array(8).fill(0),first=Array(8).fill(null),last=Array(8).fill(null),sample=[];
 for(let m=low;m<=high;m++)if(prime[m]){
  const k=flags[m-low];counts[k]++;if(first[k]===null)first[k]=m;last[k]=m;if(k===7&&sample.length<20)sample.push(m)
 }
 return {low,high,displacements:ds,prime_roots:counts.reduce((a,b)=>a+b,0),mask_counts:counts,first_roots:first,last_roots:last,first_twenty_all_three:sample,verified_modular_square_roots:testedSplits}
}
module.exports={countProfiles};
if(require.main===module)console.log(JSON.stringify(countProfiles(...process.argv.slice(2).map(Number)),null,2));
