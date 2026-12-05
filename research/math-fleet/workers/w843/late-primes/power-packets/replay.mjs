function checkPowerPackets() {
 const limit=262144,least=new Int32Array(limit+1);
 for(let q=2;q<=limit;q++){if(least[q])continue;for(let n=q;n<=limit;n+=q)if(!least[n])least[n]=q;}
 const primeAfter=n=>{let p=n+1;while(p<=limit&&least[p]!==p)p++;if(p>limit)throw Error('prime sieve exhausted');return p};
 const mod=(a,q)=>(a%q+q)%q;
 const inv=(a,q)=>{let t=0n,nt=1n,r=q,nr=mod(a,q);while(nr){const z=r/nr;[t,nt]=[nt,t-z*nt];[r,nr]=[nr,r-z*nr];}if(r!==1n)throw Error("nonunit");return mod(t,q)};
 function row(k){const m=Math.floor(k/2),R=Math.max(3,m),L=Math.ceil(Math.log2(k)),E=2*(L+1),old=[];
   for(let q=3;q<=R;q+=2)if(least[q]===q)old.push(q);
   let last=R;const reserve=Array.from({length:E},()=>{const q=primeAfter(last);last=q;return q});
   const site=i=>i%2?Math.max(0,m-2**Math.floor(i/2)):m+2**Math.floor(i/2);
   const residue=q=>{const i=reserve.indexOf(q);return i<0?m:site(i)};
   return {k,m,R,L,E,old,reserve,residue};}
 let sites=0,exceptional=0,affine=0,cases=0,maxReserve=0;
 for(let k=1;k<=2048;k++){
   const {m,R,L,E,old,reserve,residue}=row(k);
   maxReserve=Math.max(maxReserve,reserve.at(-1));
   for(let t=0;t<k;t++){
     let d=Math.abs(t-m),q;
     if(!d)q=3;else {let odd=d;while(odd%2===0)odd/=2;if(odd===1){const a=Math.round(Math.log2(d));if(a>L)throw Error("power exponent");q=reserve[2*a+(t<m?1:0)];exceptional++;}else q=least[odd];}
     if(!(old.includes(q)||reserve.includes(q))||mod(BigInt(t-residue(q)),BigInt(q)))throw Error("power packet miss");
     sites++;
   }
 }
 let seed=71529;const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let k=1;k<=80;k++){
   const {old,reserve,residue}=row(k),ps=[...old,...reserve],stride=2n*BigInt(primeAfter(reserve.at(-1)));
   for(let rep=0;rep<32;rep++){
     const start=BigInt(next()),targets=ps.map(p=>BigInt(next()%p));let shift=0n,period=1n;
     for(let i=0;i<ps.length;i++){const q=BigInt(ps[i]),wanted=mod((targets[i]-start)*inv(stride,q)-BigInt(residue(ps[i])),q);shift+=period*mod((wanted-shift)*inv(period,q),q);period*=q;}
     for(let t=0;t<k;t++){const n=start+stride*(shift+BigInt(t));if(!ps.some((q,i)=>n%BigInt(q)===targets[i]))throw Error("affine power packet miss");affine++;}
     cases++;
   }
 }
 return {widths_through:2048,primitive_sites:sites,exceptional_sites:exceptional,
   largest_reserve_used:maxReserve,affine_widths_through:80,crt_packets:cases,affine_sites:affine};
}

process.stdout.write(JSON.stringify(checkPowerPackets(),null,2)+"\n");
