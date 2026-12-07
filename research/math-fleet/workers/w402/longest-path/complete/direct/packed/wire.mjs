// Four independent streams separate instructions, backwards distances, image IDs
// and path IDs. A small canonical Huffman table codes each magnitude. Its lower
// bits remain literal, and every original instruction is reconstructed verbatim.
function instructions(wire) {
  const o=[],d=[],m=[],p=[];let i=0;
  function read(){let x=0,unit=1;for(let k=0;k<8;k++){if(i>=wire.length)throw Error('truncated integer');const b=wire[i++];x+=(b&127)*unit;if(b<128)return x;unit*=128;}throw Error('large integer');}
  while(i<wire.length){
    const op=wire[i++];o.push(op);
    if(op===23){d.push(read());m.push(read());}
    else if(op>=50){const k=read();p.push(k);for(let j=0;j<k;j++)p.push(read());}
    else if(op>=26)p.push(read());
    else if(op===0||op===24||op===25)throw Error('unknown instruction');
  }
  return [o,d,m,p];
}
function lengths(vals) {
  const freq=new Map();
  for(const k of vals)freq.set(k,(freq.get(k)??0)+1);
  if(!freq.size)return [];
  const queue=[...freq].map(([k,n])=>({n,first:k,k}));
  while(queue.length>1){queue.sort((a,b)=>a.n-b.n||a.first-b.first);
    const a=queue.shift(),b=queue.shift();queue.push({n:a.n+b.n,first:Math.min(a.first,b.first),a,b});
  }
  const l=[];
  function visit(t,depth){if('k'in t)l[t.k]=Math.max(1,depth);else{visit(t.a,depth+1);visit(t.b,depth+1);}}
  visit(queue[0],0);return Array.from({length:l.length},(_,i)=>l[i]??0);
}
function codebook(l) {
  let code=0,bits=0;const enc=[],dec=new Map();
  for(const [k,len] of l.map((n,i)=>[i,n]).filter(x=>x[1]).sort((a,b)=>a[1]-b[1]||a[0]-b[0])) {
    code*=2**(len-bits);bits=len;if(code>=2**len)throw Error('overfull table');
    enc[k]=[code,len];dec.set(2**len+code,k);code++;
  }
  return {enc,dec};
}
function stream(values,mag) {
  const kinds=values.map(x=>mag?Math.floor(Math.log2(x+1)):x),l=lengths(kinds),c=codebook(l);
  const out=[];let buf=0,width=0;
  function bits(x,n){for(let k=n-1;k>=0;k--){buf=2*buf+((x>>k)&1);width++;if(width===8){out.push(buf);width=0;buf=0;}}}
  for(let j=0;j<values.length;j++){
    const k=kinds[j];bits(...c.enc[k]);if(mag)bits(values[j]+1-2**k,k);
  }
  if(width)out.push(buf<<(8-width));
  return {count:values.length,lengths:l,bytes:Uint8Array.from(out)};
}
function restore(s,mag) {
  const book=codebook(s.lengths),out=[];let offset=0;
  function bit(){if(offset>=8*s.bytes.length)throw Error('truncated bit string');const val=(s.bytes[offset>>3]>>(7-(offset&7)))&1;offset++;return val;}
  for(let i=0;i<s.count;i++){let key=1;while(!book.dec.has(key)){key=2*key+bit();if(key>=2**30)throw Error('Huffman code');}
    const symbol=book.dec.get(key);
    if(!mag)out.push(symbol);
    else{let v=1;for(let j=0;j<symbol;j++)v=2*v+bit();out.push(v-1);}
  }
  if(s.bytes.length!==Math.ceil(offset/8))throw Error('unused payload');
  return out;
}
function integer(out,n){do{const b=n%128;n=Math.floor(n/128);out.push(b+(n?128:0));}while(n);}
export function packWire(input) {
  const out=[];
  instructions(input).forEach((v,i)=>{const s=stream(v,i>0);integer(out,s.count);integer(out,s.bytes.length);
    out.push(s.lengths.length,...s.lengths);for(const b of s.bytes)out.push(b);});
  return Uint8Array.from(out);
}
export function unpackWire(data) {
  let off=0;function read(){if(off>=data.length)throw Error('truncated');return data[off++];}
  function num(){let n=0,u=1;for(let i=0;i<8;i++){const b=read();n+=(b&127)*u;if(b<128)return n;u*=128;}throw Error('integer');}
  let all=[];
  for(let i=0;i<4;i++){const count=num(),n=num(),l=Array.from({length:read()},read);
    if(off+n>data.length)throw Error('stream length');
    all.push(restore({count,lengths:l,bytes:data.slice(off,off+n)},i>0));off+=n;}
  if(off!==data.length)throw Error('extra input');
  const [o,d,m,p]=all,ix=[0,0,0],out=[];
  function arg(a,j){if(ix[j]>=a.length)throw Error('absent argument');const v=a[ix[j]++];integer(out,v);return v;}
  for(const op of o){out.push(op);if(op===23){arg(d,0);arg(m,1);}
    else if(op>=50){const k=arg(p,2);for(let j=0;j<k;j++)arg(p,2);}else if(op>=26)arg(p,2);}
  if(ix[0]!==d.length||ix[1]!==m.length||ix[2]!==p.length)throw Error('extra arguments');
  return Uint8Array.from(out);
}
