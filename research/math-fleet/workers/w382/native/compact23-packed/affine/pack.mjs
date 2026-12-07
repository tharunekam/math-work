/** Canonical Huffman codes for the physical windows and relative weights. */
function codebook(frequencies) {
  const entries=[...frequencies].sort(([a],[b])=>a-b);
  const queue=entries.map(([symbol,n])=>({n,first:symbol,symbol}));
  while(queue.length>1) {
    queue.sort((a,b)=>a.n-b.n||a.first-b.first);
    const left=queue.shift(),right=queue.shift();
    queue.push({n:left.n+right.n,first:Math.min(left.first,right.first),left,right});
  }
  const sizes=[];
  function run(t,depth){
    if(t.symbol!==undefined){sizes.push([t.symbol,Math.max(1,depth)]);return;}
    run(t.left,depth+1);run(t.right,depth+1);
  }
  run(queue[0],0);return sizes.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
}
function canonical(book) {
  const map=new Map();let num=0,prev=0;
  for(const [symbol,len] of book){
    num*=2**(len-prev);
    if(len>30||num>=2**len||map.has(symbol))throw Error('invalid prefix code');
    map.set(symbol,[num,len]);num++;prev=len;
  }
  return map;
}
function geometry(a,d,k) {return a+90*(d-1+29*(k-1));}
function base64(bytes) {
  const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  let out='';
  for(let i=0;i<bytes.length;i+=3){
    const n=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);
    out+=alphabet[n>>18]+alphabet[n>>12&63]+(i+1<bytes.length?alphabet[n>>6&63]:'=')+(i+2<bytes.length?alphabet[n&63]:'=');
  }
  return out;
}
export function packAffines(rows) {
  const geo=new Map(),weights=new Map(),denominators=new Set();
  function inc(m,x){m.set(x,(m.get(x)||0)+1);}
  function collect(t) {
    if(t[0]==='s'){collect(t[2]);collect(t[3]);return;}
    denominators.add(t[1]);
    for(const [a,d,k,c,w] of t[2]){
      inc(geo,geometry(a,d,k));
      if(t[1]!==1)inc(weights,w===t[1]?0:w);
      if(w>t[1])throw Error('non-normalized leaf weight');
    }
  }
  for(const r of rows)collect(r.certificate);
  const den=[...denominators].sort((a,b)=>a-b);
  const tables={version:1,denominators:den,geometry:codebook(geo),weights:codebook(weights)};
  const g=canonical(tables.geometry),v=canonical(tables.weights);
  const encoded=[];
  for(const r of rows){
    const bytes=[];let held=0,n=0,total=0;
    function bit(b){held|=b<<n;n++;total++;if(n===8){bytes.push(held);held=0;n=0;}}
    function integer(x,len){if(x<0||x>=2**len)throw Error('out of range');for(let j=0;j<len;j++)bit((x>>>j)&1);}
    function symbol(value,map){const [code,len]=map.get(value);for(let j=len-1;j>=0;j--)bit(code>>>j&1);}
    function tree(t){
      if(t[0]==='s'){bit(1);integer(t[1]-45,6);tree(t[2]);tree(t[3]);return;}
      bit(0);integer(den.indexOf(t[1]),4);integer(t[2].length,7);
      for(const [a,d,k,c,w] of t[2]){symbol(geometry(a,d,k),g);if(t[1]!==1)symbol(w===t[1]?0:w,v);}
    }
    tree(r.certificate);bit(1);if(n)bytes.push(held);
    encoded.push([r.word,total,base64(bytes)]);
  }
  return {tables,encoded};
}
