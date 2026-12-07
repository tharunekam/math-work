/** Encode an exact bipartite matching for each denser parity profile of a 45-site board. */
export function parityMatchings(profiles) {
  const families=[];
  for(const [p,k] of [[0,12],[0,13],[0,14],[1,12],[1,13]]) {
    const n=23-p,m=22+p,target=23-k,leftSize=Math.ceil(m/2),rightSize=Math.floor(m/2),rules=[];
    for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){
      const row=[a,a+d,a+2*d,a+3*d],fixed=row.filter(i=>i%2===p).map(i=>i>>1),
        moving=row.filter(i=>i%2!==p).map(i=>i>>1);
      const u=moving.find(i=>i%2===0)>>1,v=moving.find(i=>i%2===1)>>1;
      rules.push({condition:(1<<fixed[0])|(1<<fixed[1]),u,v,code:32*a+d});
    }
    const rows=[],hist={};
    for(const word of profiles[n][k]){
      const edge=Array.from({length:leftSize},()=>new Int16Array(rightSize).fill(-1));
      for(const r of rules)if((word&r.condition)===r.condition&&edge[r.u][r.v]===-1)edge[r.u][r.v]=r.code;
      const inverse=new Int8Array(rightSize).fill(-1);
      function augment(u,seen){
        for(let v=0;v<rightSize;v++)if(edge[u][v]>=0&&!seen[v]){
          seen[v]=1;
          if(inverse[v]===-1||augment(inverse[v],seen)){inverse[v]=u;return true;}
        }
        return false;
      }
      for(let u=0;u<leftSize;u++)augment(u,new Uint8Array(rightSize));
      const matched=new Int8Array(leftSize).fill(-1);
      for(let v=0;v<rightSize;v++)if(inverse[v]>=0)matched[inverse[v]]=v;
      const mate=Array.from(matched),available=Array.from({length:rightSize},(_,v)=>v);
      let used=0,rank=0,mult=1,pairs=0;
      for(let u=0;u<leftSize;u++){
        const v=mate[u];if(v<0)continue;
        const j=available.indexOf(v);if(j<0)throw Error('nonmatching');
        used|=1<<u;rank+=j*mult;mult*=available.length;available.splice(j,1);pairs++;
      }
      const code=rank*2**leftSize+used;
      if(!Number.isSafeInteger(code))throw Error('matching too large');
      // Decode independently, recovering even endpoints in increasing order.
      const available2=Array.from({length:rightSize},(_,v)=>v),groups=[];
      let remainder=Math.floor(code/2**leftSize);
      for(let u=0;u<leftSize;u++){
        if(!(used&(1<<u))){groups.push([2*u]);continue;}
        const radix=available2.length,index=remainder%radix;
        remainder=Math.floor(remainder/radix);
        const v=available2.splice(index,1)[0];
        if(edge[u][v]<0||v!==mate[u])throw Error('invalid physical matching');
        groups.push([2*u,2*v+1]);
      }
      for(const v of available2)groups.push([2*v+1]);
      if(remainder||groups.flat().sort((a,b)=>a-b).some((v,i)=>v!==i))throw Error('bad partition');
      hist[pairs]=(hist[pairs]||0)+1;rows.push([word,code]);
    }
    families.push({p,k,m,target,rows,hist});
  }
  return families;
}
