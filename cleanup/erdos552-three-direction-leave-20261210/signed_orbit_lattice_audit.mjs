// Exact integer audit of the signed-orbit lattice slice formula. All tested integer operations are below 2^53.
function audit(){
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 const representation=p=>{for(let a=1;3*a*a<p;a++){let b=Math.floor((Math.sqrt(4*p-3*a*a)-a)/2);if(b>a&&a*a+a*b+b*b===p)return [a,b]}throw Error("norm "+p)};
 function count(p,a,b,L){
   let n=0;
   for(let x=1;x*p<=(a+2*b)*L;x++){
     const lo=Math.max(Math.ceil((a*x-L)/b),Math.ceil((1-b*x)/(a+b)),Math.ceil((L+1-(a+b)*x)/a));
     const hi=Math.min(Math.floor((a*x-1)/b),Math.floor((L-b*x)/(a+b)),Math.floor((p-L-1-(a+b)*x)/a));
     n+=Math.max(0,hi-lo+1);
   }
   return n;
 }
 const stats={primeFields:0,allLengths:0,sampledLengths:0,orbitTriples:0,sliceIterations:0,directPairChecks:0,maxPrime:0};
 for(let p=7;p<=50000;p+=6){if(!prime(p))continue; if(p>5000&&p%60!==7)continue;
   const [a,b]=representation(p),h=(p-1)/2;
   const abs=x=>{x=((x%p)+p)%p;return Math.min(x,p-x)};
   let z=2;while((z*z+z+1)%p!==0)z++;
   let diff=new Int32Array(h+2),seen=new Uint8Array(h+1);
   for(let u=1;u<=h;u++){if(seen[u])continue;
     let q=[u,abs(z*u),abs(z*z%p*u)].sort((x,y)=>x-y);
     check(new Set(q).size===3,"orbit");for(let t of q){check(!seen[t],"partition");seen[t]=1}
     diff[q[1]]++;diff[q[2]]--;stats.orbitTriples++;
   }
   let want=0;for(let L=0;L<=h;L++){want+=diff[L];if(p>5000&&L!==h&&L!==b&&L!==b-1&&L!==a+b&&L%97!==0)continue;
     const got=count(p,a,b,L);check(got===want,`slice ${p} ${L} ${got} ${want}`);
     if(p<=5000)stats.allLengths++;else stats.sampledLengths++;
     stats.sliceIterations+=Math.floor((a+2*b)*L/p);
     let area2=L*L-Math.max(0,3*L-p)**2;
     // Verify the deliberately loose explicit geometric discrepancy bound using integer arithmetic.
     // sqrt(p) replaced with floor(sqrt(p)) only to check a weaker rational bound;
     // the theorem itself uses the actual square root and follows from a tiling argument.
     let s=Math.floor(Math.sqrt(p));check(Math.abs(2*p*got-area2)*s<=2*p*(16*L+32*s),"area bound");
     if(p<=199){let brute=0;for(let u=1;u<=L;u++)for(let v=u+1;v<=L;v++)if(u+v>L&&u+v<p-L&&(u*u+u*v+v*v)%p===0)brute++;
       check(brute===got,`direct ${p} ${L}`);stats.directPairChecks++}
   }
   stats.primeFields++;stats.maxPrime=p;
 }
 return stats;
}
console.log(JSON.stringify(audit(),null,2));
