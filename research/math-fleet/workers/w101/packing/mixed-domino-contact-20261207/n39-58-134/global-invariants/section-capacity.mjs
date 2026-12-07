export function sectionCapacity(labels,side,chosenSections) {
  // A mask represents one candidate section in the perpendicular direction.
  const n=labels.length, full=(1<<n)-1, widths=Array(n).fill(0);
  if(n>30||n<1)throw Error('This implementation supports between 1 and 30 labels');
  const suffix=Array(n+1).fill(0);
  for(let i=n-1;i>=0;i--)suffix[i]=suffix[i+1]+labels[i]+1;
  let candidates=[];
  function enumerate(i,mask,lo,hi){
    if(lo>side||hi+suffix[i]<side)return;
    if(i===n){if(hi>=side)candidates.push(mask);return;}
    enumerate(i+1,mask,lo,hi);
    enumerate(i+1,mask|(1<<i),lo+labels[i],hi+labels[i]+1);
  }
  enumerate(0,0,0,0);
  const counts=[],seen=new Set();let firstFailure=null,firstEmpty=null;
  for(const section of chosenSections){
    let mask=0,span=0;for(const [k,w] of section){const i=labels.indexOf(k);if(i<0||(mask&(1<<i))||(w!==k&&w!==k+1))throw Error('invalid section');
      if(widths[i]&&widths[i]!==w)throw Error('inconsistent global orientation');
      widths[i]=w;mask|=1<<i;span+=w;
    }
    if(span!==side)throw Error('section has wrong length');
    if(seen.has(mask))continue;seen.add(mask);
    candidates=candidates.filter(c=>{
      const common=mask&c;if(!common||(common&(common-1)))return false;
      let min=0,max=0;for(let bits=c;bits;bits&=bits-1){
        const i=31-Math.clz32(bits&-bits),w=widths[i],k=labels[i];
        min+=w?2*k+1-w:k;max+=w?2*k+1-w:k+1;
      }
      return min<=side&&side<=max;
    });
    counts.push(candidates.length);
    if(!candidates.length){if(!firstFailure)firstFailure={prefix:seen.size,kind:'empty'};firstEmpty=seen.size;break;}
    if(firstFailure)continue;
    const implies=Array(n).fill(full);let union=0;
    for(const c of candidates){union|=c;for(let bits=c;bits;bits&=bits-1)implies[31-Math.clz32(bits&-bits)]&=c;}
    for(let i=0;i<n&&!firstFailure;i++){
      if(!(union&(1<<i))){firstFailure={prefix:seen.size,kind:'absent',label:labels[i]};break;}
      const least=widths[i]||labels[i];
      for(let j=0;j<n;j++)if((implies[i]&(1<<j))&&least>(widths[j]||labels[j]+1)){firstFailure={prefix:seen.size,kind:'forced inclusion',first:labels[i],second:labels[j]};break;}
    }
  }
  return {counts,firstFailure,firstEmpty};
}
