/** Compare every locally ranked matching with its independent universal factoradic representation. */
export function auditProfiles(families,universal) {
  function choose(n,k){if(k>n)return 0;let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return Math.round(a);}
  let matched=0,singletons=0,checked=0;
  for(let t=0;t<families.length;t++){
    const f=families[t],p=f.p,q=1-p,l=(23+p)>>1,r=(22+p)>>1;let rowNo=0;
    for(const batch of f.batches)for(const [w,count,subset,code] of batch.raw){
      const bit=i=>i>=0&&i<45&&i%2===p&&(w&(1<<(i>>1)));
      let k=count,rank=subset,missing=0;
      for(let n=l-1;n>=0;n--)if(k&&choose(n,k)<=rank){rank-=choose(n,k);missing|=1<<n;k--;}
      if(k||rank)throw Error('subset decoding');
      let used=0,raw=code,fullRank=0,place=1;
      const inverse=Array.from({length:r},(_,i)=>i),physical=[];
      for(let u=0;u<l;u++){
        const x=4*u+q;
        if(missing&(1<<u)){physical.push(x);singletons++;continue;}
        const options=[];
        for(const v of inverse){
          const y=4*v+2+q,lo=Math.min(x,y),hi=Math.max(x,y),d=(hi-lo)/2;
          if(!bit(lo+d))continue;
          const a=d<=lo&&bit(lo-d)?lo-d:bit(hi+d)?lo:-1;
          if(a>=0)options.push([v,a,d]);
        }
        if(!options.length)throw Error('empty matching');
        const [v,a,d]=options[raw%options.length];raw=Math.floor(raw/options.length);
        const seq=[a,a+d,a+2*d,a+3*d],residue=seq.filter(j=>!bit(j));
        if(seq[3]>=45||d<=0||residue.length!==2||!residue.includes(x)||!residue.includes(4*v+2+q))throw Error('invalid four-term witness');
        physical.push(...residue);const j=inverse.indexOf(v);fullRank+=j*place;place*=inverse.length;
        inverse.splice(j,1);matched++;used|=1<<u;
      }
      for(const v of inverse){physical.push(4*v+2+q);singletons++;}
      physical.sort((a,b)=>a-b);
      if(raw||physical.length!==22+p||physical.some((val,i)=>val!==2*i+q))throw Error('wrong physical partition');
      const want=universal[t].rows[rowNo++];if(want[0]!==w||want[1]!==fullRank*2**l+used)throw Error('different matching');
      checked++;
    }
    if(rowNo!==universal[t].rows.length)throw Error('incomplete family');
  }
  return {profiles:checked,matched,singletons};
}
