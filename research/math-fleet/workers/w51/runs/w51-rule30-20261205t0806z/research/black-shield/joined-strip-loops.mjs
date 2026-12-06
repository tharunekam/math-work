export function joinedLoops(trace, at, copies) {
  const width=trace.width, size=2**width, mask=size-1, high=size/2;
  const clock=trace.center, length=clock.length*copies;
  if (clock[at%clock.length]!=='0') throw Error('The selected phase is black');
  function predecessors(y, center) {
    const out=[];
    for(let ext=0;ext<2;ext++) for(let current=0;current<2;current++) {
      let r=ext,c=current,x=c*high;
      for(let j=width-1;j>0;j--) {
        const l=((y>>>j)&1) ^ (c|r);
        x|=l<<(j-1);
        r=c; c=l;
      }
      if((center ^ (c|r))===(y&1))out.push([x,ext]);
    }
    return out;
  }
  function branch(value) {
    const levels=[Uint32Array.of(trace.initial)];
    for(let t=0;t<length;t++) {
      let rows=levels[t];
      if(t===at) {rows=rows.filter(x=>(x&1)===value);levels[t]=rows;}
      const next=new Set(), center=Number(clock[t%clock.length]);
      for(const x of rows) {
        const y=(((x<<1)|center)^(x|(x>>>1)))&mask;
        next.add(y);
        if(!(x&high))next.add(y^high);
      }
      levels.push(Uint32Array.from(next));
    }
    if(!levels.at(-1).includes(trace.initial))return null;
    let y=trace.initial,output='';
    for(let t=length-1;t>=0;t--) {
      const options=predecessors(y,Number(clock[t%clock.length]));
      const selected=options.find(([x])=>levels[t].includes(x));
      if(!selected)throw Error('No valid predecessor in recorded image');
      y=selected[0];output=selected[1]+output;
    }
    if(y!==trace.initial)throw Error('Cylinder does not begin at chosen origin');
    return output;
  }
  const zero=branch(0), one=branch(1);
  if(zero===null || one===null)return null;
  return {width,center:clock,initial:trace.initial,length,at,exterior:[zero,one]};
}

export function verifyLoops(trace) {
  for(const [value,tape] of trace.exterior.entries()) {
    let row=trace.initial;
    for(let t=0;t<trace.length;t++) {
      if(t===trace.at && (row&1)!==value)throw Error('Endpoint observation mismatch');
      const x=Array.from({length:trace.width},(_,j)=>(row>>>j)&1);
      const center=Number(trace.center[t%trace.center.length]),outside=Number(tape[t]);
      if(outside!==0 && outside!==1)throw Error('Non-binary exterior');
      row=0;
      for(let j=0;j<x.length;j++) {
        const l=j?x[j-1]:center,r=j+1<x.length?x[j+1]:outside;
        row+=(l^(x[j]|r))*2**j;
      }
    }
    if(row!==trace.initial)throw Error('The end row differs from the joint initial row');
  }
}
