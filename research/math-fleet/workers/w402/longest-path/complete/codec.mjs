// A compact literal/match block encoding with no dictionaries outside a single path order.
export function compress(data) {
  const out=[],last=new Map(),prev=new Int32Array(data.length).fill(-1);
  const key=i=>(data[i]<<16)|(data[i+1]<<8)|data[i+2];
  function index(p){if(p+2<data.length){const k=key(p);prev[p]=last.get(k)??-1;last.set(k,p);}}
  function extra(n){while(n>=255){out.push(255);n-=255;}out.push(n);}
  for(let anchor=0,pos=0;;) {
    let length=0,distance=0;
    if(pos+4<=data.length) {
      let q=last.get(key(pos))??-1;
      for(let attempts=0;q>=0 && pos-q<=65535 && attempts<48;attempts++,q=prev[q]){
        let n=0;while(pos+n<data.length && data[q+n]===data[pos+n])n++;
        if(n>length && n>=4){length=n;distance=pos-q;}
      }
    }
    if(length || pos===data.length) {
      const literal=pos-anchor;
      out.push(16*Math.min(15,literal)+Math.min(15,Math.max(0,length-4)));
      if(literal>=15)extra(literal-15);
      for(let i=anchor;i<pos;i++)out.push(data[i]);
      if(!length)break;
      out.push(distance&255,distance>>8);
      if(length-4>=15)extra(length-19);
      for(let i=pos;i<pos+length;i++)index(i);
      pos+=length;anchor=pos;
    }else {index(pos);pos++;}
  }
  return Uint8Array.from(out);
}
export function decompress(data,size) {
  const out=new Uint8Array(size);let i=0,j=0;
  function read(){if(i>=data.length)throw Error('truncated block');return data[i++];}
  function extend(q){if(q===15){let b;do{b=read();q+=b;}while(b===255);}return q;}
  while(i<data.length) {
    const token=read(),l=extend(token>>4);
    if(i+l>data.length || j+l>size)throw Error('invalid literal length');
    for(let k=0;k<l;k++)out[j++]=read();
    if(i===data.length)break;
    const offset=read()+256*read(),m=4+extend(token&15);
    if(offset<=0 || offset>j || j+m>size)throw Error('invalid match');
    for(let k=0;k<m;k++) {out[j]=out[j-offset];j++;}
  }
  if(j!==size)throw Error('wrong decoded length');
  return out;
}
