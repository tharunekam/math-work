function census(feed,maxWidth) {
  const all=[];
  for(let w=0;w<=maxWidth;w++){
    const limit=2**w, mask=limit-1;
    const seen=new Uint8Array(Math.ceil(limit/8));
    let order=1,cycles=0,witness=0; const histogram={};
    for(let start=0;start<limit;start++){
      if(seen[start>>>3] & 1<<(start&7))continue;
      let x=start,length=0;
      do{
        if(seen[x>>>3] & 1<<(x&7))throw Error("Nonreturning driven orbit");
        seen[x>>>3] |= 1<<(x&7);
        for(let t=0;t<28;t++){
          const row=(x<<2)|feed[t];
          x=(x^((row>>>1)|row))&mask;
        }
        length++;
      }while(x!==start);
      if((length & (length-1))!==0)throw Error("Non-dyadic monodromy");
      if(order<length){order=length;witness=start;}
      cycles++;histogram[length]=(histogram[length]||0)+1;
    }
    all.push({w,normalized_interior_words:limit,cycles,histogram,monodromy_order:order,
              realizing_seed:witness,physical_period:28*order,physical_dyadic_exponent:2+Math.log2(order)});
  }
  return all;
}
const feed=[0,0,0,3,0,3,0,3,0,0,1,2,1,3,1,3,0,0,3,1,2,2,2,3,0,1,2,3];
console.log(JSON.stringify(census(feed,22),null,2));
