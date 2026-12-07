export function rightBlocked(word) {
  let all=0n;
  for(let d=1n;d<=29n;d++){
    const a=word>>d,b=word<<d,aa=a>>d,bb=b<<d;
    all|= a&aa&(aa>>d) | b&a&aa | bb&b&a | (bb<<d)&bb&b;
  }
  return (all>>45n)&((1n<<45n)-1n);
}

/** Produce explicit ordinary-kernel split/interval certificates, using only widths through 23. */
export function intervalTree(seed, target) {
  const full=(1n<<45n)-1n;
  const caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
  const pop16=new Uint8Array(65536);
  for(let i=1;i<65536;i++)pop16[i]=pop16[i>>1]+(i&1);
  const flags=Array.from({length:45},(_,i)=>1n<<BigInt(i));
  const banned=new Map(), bounds=new Map();
  function block(on){
    let b=banned.get(on);
    if(b===undefined){b=rightBlocked(BigInt(seed)|(on<<45n));banned.set(on,b);}
    return b;
  }
  function bound(available) {
    let v=bounds.get(available);
    if(v!==undefined)return v;
    const dist=new Uint8Array(46),widths=new Uint8Array(46);
    dist.fill(46);dist[0]=0;
    for(let i=0;i<45;i++){
      const field=Number(available>>BigInt(i)&8388607n);
      for(let k=1;k<=Math.min(23,45-i);k++){
        const mask=field&((1<<k)-1),count=pop16[mask&65535]+pop16[mask>>>16];
        const d=dist[i]+Math.min(caps[k],count);
        if(d<dist[i+k] || d===dist[i+k] && k>widths[i+k]){dist[i+k]=d;widths[i+k]=k;}
      }
    }
    const layout=[];
    for(let p=45;p;){const k=widths[p];layout.push(k);p-=k;}
    v={value:dist[45],layout:layout.reverse()};bounds.set(available,v);
    return v;
  }
  let nodes=0;
  function go(on,off) {
    nodes++;
    const open=full&~(block(on)|off),v=bound(open);
    if(v.value<=target)return {widths:v.layout};
    let best=null,score=Infinity;
    for(let i=0;i<45;i++) {
      const flag=flags[i];if(!(open&~on&flag))continue;
      const n=bound(open&~flag).value,y=bound(full&~(block(on|flag)|off)).value;
      const d=Math.max(n,y)*10000+(n+y)*100+Math.abs(22-i);
      if(d<score){score=d;best=i;}
    }
    if(best===null)throw Error('upper bound has a live obstruction '+[seed,target,on,off,open,v.value]);
    const f=flags[best];
    return {site:45+best,no:go(on,off|f),yes:go(on|f,off)};
  }
  const tree=go(0n,0n);
  return {seed,target,nodes,tree};
}
