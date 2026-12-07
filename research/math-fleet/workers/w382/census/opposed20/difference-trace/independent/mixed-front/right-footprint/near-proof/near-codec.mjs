/** A variable-length integer consists of unsigned base-128 groups, least significant first. */
export function encodeHigh(tree){
  const bytes=[];
  function nat(n){while(n>=128){bytes.push(128+(n%128));n=Math.floor(n/128);}bytes.push(n);}
  function put(t){
    if('conflict' in t){bytes.push(255);nat(t.conflict);return;}
    bytes.push(t.reduce.length);
    for(const [i,j] of t.reduce){nat(i);bytes.push(j);}
    if('pack' in t){bytes.push(32+t.pack.length);for(const i of t.pack)nat(i);return;}
    bytes.push(t.site);put(t.no);put(t.yes);
  }
  put(tree);return Uint8Array.from(bytes);
}
export function verifyNear(bytes,edges,bound){
  const limit=(1<<22)-1;let cursor=0,nodes=0,units=0,packed=0;
  function read(){if(cursor>=bytes.length)throw Error('short tree');return bytes[cursor++];}
  function nat(){let n=0,p=1;for(;;){const v=read();n+=(v&127)*p;if(v<128)return n;p*=128;if(p>2**28)throw Error('large index');}}
  function edge(){const i=nat();if(i>=edges.length)throw Error('invalid edge');return edges[i];}
  function run(on,off){
    nodes++;const count=read();
    if(count===255){const e=edge();if(e&~on)throw Error('unconfirmed conflict');return;}
    for(let i=0;i<count;i++){
      const e=edge(),j=read();if(j>=22||(e&~on)!==2**j)throw Error('bad forced site');
      off|=2**j;units++;
    }
    const tag=read();
    if(tag<32){if(tag>=22)throw Error('bad split');run(on,off|2**tag);run(on|2**tag,off);return;}
    const n=tag-32;let available=limit&~off,remaining=available;
    for(let i=0;i<n;i++){
      const e=edge();
      if(e&~(remaining|on))throw Error('overlapping disjoint omissions');
      remaining&=~e;
    }
    if(available.toString(2).replaceAll('0','').length>bound+n)throw Error('insufficient packing');
    packed+=n;
  }
  run(0,0);if(cursor!==bytes.length)throw Error('trailing proof');return {nodes,units,packed,bytes:cursor};
}