/** Translate row-local Huffman payloads into a little-endian stream of word deltas and trees. */
export function compactRight(rows,first=0) {
  const base='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',
    url='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
  const bits=[];let prior=first;
  const push=(x,n)=>{for(let j=0;j<n;j++)bits.push(Math.floor(x/2**j)%2);};
  for(const [word,size,str] of rows) {
    if(word<prior)throw Error('row order');
    for(let v of [word-prior,size]){do{const digit=v%32;v=Math.floor(v/32);push(digit+(v?32:0),6);}while(v);}
    prior=word;
    const bytes=[];
    for(let i=0;i<str.length;i+=4){const c=[...str.slice(i,i+4)].map(z=>z==='='?0:base.indexOf(z));if(c.some(x=>x<0))throw Error('original armoring');
      const v=c[0]*262144+c[1]*4096+c[2]*64+c[3];bytes.push(v>>16);if(str[i+2]!=='=')bytes.push(v>>8&255);if(str[i+3]!=='=')bytes.push(v&255);}
    if(bytes.length!==Math.ceil(size/8))throw Error('original length');
    for(let i=0;i<size;i++)bits.push(bytes[i>>3]>>(i%8)&1);
  }
  let data='';for(let i=0;i<bits.length;i+=6){let x=0;for(let j=0;j<6;j++)x+=(bits[i+j]||0)<<j;data+=url[x];}
  return {first,rows:rows.length,bits:bits.length,data};
}
export function prefixTerm(book) {
  let first=0,len=0;const root={};
  for(const [value,l] of book){first*=2**(l-len);let cur=root;
    for(let j=l-1;j>=0;j--){if(cur.v!==undefined)throw Error('prefix collision');const b=first>>>j&1;cur[b]??={};cur=cur[b];}
    if(cur.v!==undefined||cur[0]||cur[1])throw Error('duplicate word');cur.v=value;first++;len=l;}
  const term=t=>t.v!==undefined?'(.value '+t.v+')':'(.fork '+term(t[0])+' '+term(t[1])+')';
  return term(root);
}
