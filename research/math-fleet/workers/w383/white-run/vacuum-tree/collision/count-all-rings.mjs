
function renewalCount(maxP=20){
 const counts=[];
 let J=[0,0,0,3];
 for(let m=1;m<=maxP;m++){if(m>=4)J[m]=J[m-1]+2*J[m-3]+1;
   const N=2**m,mask=N-1,census=new Uint32Array(3),fiber=new Uint8Array(N);
   for(let x=0;x<N;x++){const left=((x<<1)&mask)|(x>>>(m-1)),right=(x>>>1)|((x&1)<<(m-1));fiber[left^(x|right)]++;}
   for(let y=1;y<N-1;y++){if(fiber[y]>2)throw Error('triple mixed collision');census[fiber[y]]++;}
   // A mixed output on a ring with zero same-period predecessors has a unique
   // 2m-periodic necklace by the full one-step return map; explicitly verify it.
   let swaps=0;for(let y=1;y<N-1;y++)if(!fiber[y]){
     let f=[0,1,2,3];for(let i=m-1;i>=0;i--)for(let s=0;s<4;s++){let a=f[s];f[s]=((((y>>>i)&1)^((a>>>1)|(a&1)))<<1)|(a>>>1);}
     const active=[0,1,2,3].filter(s=>f[f[s]]===s&&f[s]!==s);
     if(active.length!==2)throw Error('unexpected return sheet');swaps++;
   }
   if(swaps!==J[m]||census[2]!==J[m]-(m%3===0?3:0))throw Error('trace formula '+m);
   counts.push({period:m,doubled:swaps,unique:census[1],samePeriodTwo:census[2]});
 }
 return counts;
}

console.log(JSON.stringify(renewalCount(20),null,2));
