function physicalLanguage(nmax) {
 let totals={physical_cones:0,ternary_words:0};const cases=[];
 for(let n=1;n<=nmax;n++){
   const N=2**(2*n),center=1<<(n-1),hit=new Uint8Array(3**n);
   for(let init=0;init<N;init++){
     let y=init,h=0,current=0;
     for(let t=0;t<n;t++){
       const v=(y&center)?2:(y&(2*center))?1:0;
       if((current===1&&v===0)||(current===2&&v===1))throw Error("physical forbidden word");
       current=v===1?1:current===1&&v===2?2:0;
       h=3*h+v;y=((y<<1)^(y|(y>>>1)))&(N-1);
     }
     hit[h]=1;
   }
   let legal=0,physical=0;
   for(let k=0;k<hit.length;k++){
     const s=k.toString(3).padStart(n,'0'),allowed=!s.includes('10')&&!s.includes('121');
     if(hit[k]&&!allowed)throw Error("word scan");
     if(allowed)legal++;if(hit[k])physical++;
   }
   let a=1,b=1,c=1;
   for(let t=0;t<n;t++)[a,b,c]=[2*a+b,b+c,2*a];
   if(legal!==a||122n*BigInt(legal)*40n**BigInt(n)>234n*101n**BigInt(n))throw Error("capacity");
   totals.physical_cones+=N;totals.ternary_words+=3**n;
   cases.push({n,physical_cones:N,all_ternary_words:3**n,realized_masked_words:physical,legal_words:legal});
 }
 return {...totals,cases};
}
console.log(JSON.stringify(physicalLanguage(11),null,2));
