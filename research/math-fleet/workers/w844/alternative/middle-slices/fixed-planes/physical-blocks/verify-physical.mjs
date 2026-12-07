export function checkPhysical(rows) {
  const y=31110, x=30110134441897, stop=2343, mu=new Int8Array(y+1).fill(1), prime=new Uint8Array(y+1).fill(1), factor=new Int32Array(y+1);
  prime[0]=prime[1]=0;
  const ps=[];
  for(let k=2;k<=y;k++){
    if(!prime[k])continue;
    for(let n=k;n<=y;n+=k){if(n!==k)prime[n]=0;if(!factor[n])factor[n]=k;mu[n]*=-1;}
    for(let n=k*k;n<=y;n+=k*k)mu[n]=0;
    if(k>2 && k<stop) ps.push(k);
  }
  const operands=new Map();
  for(const p of ps) if(p>=17){const b=[];for(let n=Math.floor(y/p)+1;n<=y;n++){if(mu[n] && factor[n]>p)b.push([n,mu[n]]);}operands.set(p,b);}
  let comparisons=0;
  for(const row of rows){
    const {start:A,width:S}=row, words=new Uint32Array(S/32).fill(0xffffffff), prefix=new Uint32Array(words.length+1);
    const pop=u=>{u-=u>>>1&0x55555555;u=(u&0x33333333)+(u>>>2&0x33333333);return Math.imul((u+(u>>>4))&0xf0f0f0f,0x1010101)>>>24;};
    let value=0;
    for(const p of ps){const w=Math.floor(x/p);if(Math.floor(w/(2*A+1))<=p)break;
      if(p>=17){for(let j=0;j<words.length;j++)prefix[j+1]=prefix[j]+pop(words[j]);
        for(const [n,sign] of operands.get(p)){const stopAt=Math.max(0,Math.min(S,Math.floor((Math.floor(w/n)+1)/2)-A));if(!stopAt)break;
          const j=stopAt>>>5, rem=stopAt%32;const count=prefix[j]+(rem?pop(words[j] & (0xffffffff>>>(32-rem))):0);value+=sign*count;comparisons++;}
      }
      let first=(p-(((2*A+1)%p)*((p+1)/2))%p)%p;
      for(let b=first;b<S;b+=p)words[b>>>5] &= ~(1<<(b%32));
    }
    if(value!==row.delta)throw Error("physical block "+A+" wanted "+row.delta+", obtained "+value);
  }
  return {verified:rows.length,individual_signed_prefix_counts:comparisons};
}
