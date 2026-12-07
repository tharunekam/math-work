function audit(maximum) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const mod=(a,m)=>(a%m+m)%m;
 let roots=0,groups=0,pairs=0,flatCosets=0,dyadic=0;
 for(let n=3;n<=maximum;++n){
   const n2=BigInt(n*n), NN=BigInt(n),zs=[],flat=[];let q=n,fac=[];
   for(let p=2;p*p<=q;++p)if(q%p===0){let pe=1;while(q%p===0){q/=p;pe*=p;}fac.push(pe);}
   if(q>1)fac.push(q);
   for(let z=0;z<n;++z){if((z*z)%n===1){const Z=BigInt(z),t=((3n*Z-Z**3n)%n2+n2)%n2,tc=Number(t>n2/2n?n2-t:t);
       if((t*t-4n)%n2!==0n||(z!==1&&z!==n-1&&tc===2))throw Error('central trace');zs.push([z,tc]);++roots;
       if((n&(n-1))===0&&n>=8&&z===1+n/2){if(tc!==n*n/4+2)throw Error('dyadic scalar');dyadic++;}
     }
     if((2*z*z)%n===1){const a=BigInt(4*z%n);let t=a;for(;t<n2;t+=NN)if((t*t-8n)%n2===0n)break;if(t===a+n2)throw Error('Hensel');
       flat.push([z,Number(t>n2/2n?n2-t:t)]);}
   }
   const subsets=1<<fac.length;
   for(let s=1;s<subsets-1;s++){
     let B=1;for(let i=0;i<fac.length;i++)if(s>>i&1)B*=fac[i];
     const M=n/B;if(M<3||B%2===0)continue;
     const set=zs.filter(([z])=>z%M===1);if(set.length<2)continue;
     groups++;
     for(const [z,t] of set){if(z!==1&&t<M*M-2)throw Error('packing');for(const [v] of set){if(!set.some(([a])=>a===z*v%n))throw Error('not subgroup');++pairs;}}
     const split=new Map();for(const [a,t] of flat){const k=a%M;if(!split.has(k))split.set(k,[]);split.get(k).push(t);}
     for(const row of split.values()){if(row.filter(t=>2*t<M*M).length>1)throw Error('multiple low branches');++flatCosets;}
   }
 }
 return {through:maximum,centralSignRoots:roots,unitarySubgroups:groups,productsChecked:pairs,flatBranchCosets:flatCosets,dyadicClosedFormChecks:dyadic};
}
console.log(JSON.stringify(audit(1500),null,2));
