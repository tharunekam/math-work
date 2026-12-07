/** Store fixed-profile differences and the ranks of their legal matching choices. */
export function compactParity(families) {
  const bits=[];
  const bit=(b)=>bits.push(b?1:0);
  const uint=(x,n)=>{for(let j=0;j<n;j++)bit(Math.floor(x/2**j)%2);};
  const gamma=x=>{const n=Math.floor(Math.log2(x));for(let j=0;j<n;j++)bit(0);bit(1);uint(x-2**n,n);};
  const info=[];
  for(const f of families){
    const {p,m,rows}=f,L=Math.ceil(m/2),R=Math.floor(m/2),start=bits.length,edges=[];
    for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++) {
      const r=[a,a+d,a+2*d,a+3*d],u=r.filter(j=>j%2===p).map(j=>j>>1),v=r.filter(j=>j%2!==p).map(j=>j>>1);
      edges.push([1<<u[0]|1<<u[1],v.find(j=>j%2===0)>>1,v.find(j=>j%2===1)>>1]);
    }
    let prior=-1;
    for(const [word,code] of rows){
      const delta=word-prior;if(delta<=0)throw Error('fixed catalogue must be sorted');gamma(delta);prior=word;
      const used=code%2**L,omitted=Array.from({length:L},(_,j)=>j).filter(i=>!(used&(1<<i)));
      gamma(omitted.length-(L-R)+1);
      // Missing columns are encoded by their rank among equally sized subsets.
      let rank=0;const binom=(n,k)=>{if(k>n)return 0;let a=1;for(let j=0;j<k;j++)a=a*(n-j)/(j+1);return Math.round(a);};
      for(let j=0;j<omitted.length;j++)rank+=binom(omitted[j],j+1);
      uint(rank,Math.ceil(Math.log2(binom(L,omitted.length))));
      const adj=new Uint16Array(L);for(const [c,u,v] of edges)if((word&c)===c)adj[u]|=1<<v;
      const available=Array.from({length:R},(_,j)=>j);let z=Math.floor(code/2**L),x=0,mod=1;
      for(let i=0;i<L;i++)if(used&(1<<i)){
        const j=z%available.length;z=Math.floor(z/available.length);const wanted=available[j],choices=available.filter(v=>adj[i]&(1<<v)),index=choices.indexOf(wanted);
        if(index<0)throw Error('matching uses a nonedge');x+=index*mod;mod*=choices.length;available.splice(j,1);
      }
      // Choice radices depend on earlier choices; send rank by a self-delimiting integer.
      if(z||!Number.isSafeInteger(x))throw Error('invalid matching rank');gamma(x+1);
    }
    info.push({p,k:f.k,rows:rows.length,bitOffset:start,bits:bits.length-start});
  }
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
  let data='';for(let i=0;i<bits.length;i+=6){let c=0;for(let j=0;j<6;j++)c+=(bits[i+j]||0)<<j;data+=abc[c];}
  return {bits:bits.length,data,families:info};
}
