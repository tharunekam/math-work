export function verifyTerminal(rows, bytes, partitions, capacity) {
  let cursor=0,nodes=0,leaves=0,maxNodes=0;
  function read(){if(cursor>=bytes.length)throw Error('truncated proof');return bytes[cursor++];}
  function available(on,off) {
    let banned=off;
    for(let d=1n;d<30n;d++){
      const f=on<<d,b=on>>d;
      banned|=(b&(on>>(2n*d))&(on>>(3n*d))) | (f&b&(on>>(2n*d))) |
        ((on<<(2n*d))&f&b) | ((on<<(3n*d))&(on<<(2n*d))&f);
    }
    return Number((~banned>>67n)&((1n<<23n)-1n));
  }
  for(const [left,near,far,need] of rows){
    const held=BigInt(left)|(BigInt(near)<<45n),start=nodes;
    if(available(held,0n)!==far)throw Error('far mismatch');
    if(near.toString(2).replaceAll('0','').length+need!==20)throw Error('wrong budget');
    function visit(on,off){
      nodes++;const tag=read();
      if(tag<128){
        if(tag<67||tag>=90)throw Error('position');
        const bit=1n<<BigInt(tag);visit(on,off|bit);visit(on|bit,off);return;
      }
      leaves++;
      const parts=partitions[((tag&127)<<8)|read()];
      if(!parts||parts.some(n=>n<1||n>20)||parts.reduce((a,b)=>a+b,0)!==23)throw Error('partition');
      const mask=available(on,off);
      let pos=0,bound=0;
      for(const n of parts){bound+=capacity[(mask>>>pos)&(2**n-1)];pos+=n;}
      if(bound>=need)throw Error('invalid terminal');
    }
    visit(held,0n);maxNodes=Math.max(maxNodes,nodes-start);
  }
  if(cursor!==bytes.length)throw Error('trailing data');
  return {contexts:rows.length,nodes,leaves,maxNodes,partitions:partitions.length,bytes:bytes.length};
}