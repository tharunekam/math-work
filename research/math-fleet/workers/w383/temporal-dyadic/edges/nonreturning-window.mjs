function run(maxT=512, step=1) {
  const rot=x=>((x<<1)&65535)|(x>>>15);
  const p=[1]; for(let i=1;i<16;i++){const x=p[i-1];p.push(x^rot(x)^rot(rot(x)));}
  const basis=Array.from({length:16},(_,a)=>Array.from({length:16},(_,s)=>{
    let v=0; for(let t=0;t<16;t++)v|=((p[15-((s+16-t)%16)]>>>((t+16-a)%16))&1)<<t;return v;
  }));
  const mask=(a,b)=>{let z=0;while(b){const k=31-Math.clz32(b&-b);z^=basis[a&15][k];b&=b-1;}return z;};
  let state=1n;const rows=[];for(let t=0;t<=maxT+16;t++){rows.push(state);state=(state<<2n)^((state<<1n)|state);}
  let count=0,activeZeros=0,wholeZeros=0,sample1=null,sample2=null;
  const pop=w=>{let x=w,n=0;while(x){x&=x-1;n++;}return n;};
  for(let T=0;T<=maxT;T+=step){
    const n=2*T+18, words=[];
    for(let k=0;k<n+2;k++){
      let v=0;const j=BigInt(k-1);
      if(k>0)for(let i=0;i<16;i++)v|=Number((rows[T+i]>>j)&1n)<<i;
      words.push(v);
    }
    const h=((1-T)%16+16)%16,flux=j=>mask(h+j,words[j])^mask(h+j,words[j+1])^mask(h+j+1,words[j+1]);
    let sources=0,correction=0,fold=0,changed=0;
    for(let j=0;j<n;j++){
      const a=(h+j)&15,d=Number(((rows[T]^rows[T+16])>>BigInt(j+1))&1n);
      sources^=mask(a,words[j+1]&words[j+2]);
      if(d){correction^=basis[a][15];changed++;if(a!==8)fold^=1<<Math.min(a,16-a);}
      if(sources!==(flux(0)^flux(j+1)^correction)||(!fold)!==(!correction))throw Error([T,j,sources,correction,fold]);
      count++;
      if(changed>=8&&!correction){
        activeZeros++;
        if(!sample1||changed>sample1.changed)sample1={T,w:j+1,changed,source_mask:sources,outer_mask:flux(0),inner_mask:flux(j+1),left_words:[words[j+1],words[j+2]]};
        if(!sources){
          wholeZeros++;
          if(!sample2||changed>sample2.changed)sample2={T,w:j+1,changed,source_mask:sources,outer_mask:flux(0),inner_mask:flux(j+1),left_words:[words[j+1],words[j+2]]};
        }
      }
    }
  }
  return {maxT,step,count,nonreturning_zero_correction:activeZeros,nonreturning_zero_source:wholeZeros,most_changed_with_zero_defect:sample1,most_changed_with_zero_source:sample2};
}
console.log(JSON.stringify(run(640,1),null,2));
