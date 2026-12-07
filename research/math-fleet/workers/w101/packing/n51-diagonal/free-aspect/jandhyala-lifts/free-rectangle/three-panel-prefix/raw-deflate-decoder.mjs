/** Decode raw RFC 1951 DEFLATE from immutable ZIP corpus members. */
export function inflateRaw(input) {
  let offset=0, bits=0, available=0, target=new Uint8Array(Math.max(512,input.length*5)), out=0;
  function read(n){while(available<n){if(offset>=input.length)throw Error("truncated deflate");bits|=input[offset++]<<available;available+=8;}const v=bits&((1<<n)-1);bits>>>=n;available-=n;return v;}
  function grow(n){if(out+n<=target.length)return;let more=new Uint8Array(Math.max(out+n,target.length*2));more.set(target);target=more;}
  function tree(lens){let counts=Array(16).fill(0),next=Array(16).fill(0),maps=Array.from({length:16},()=>[]);for(const n of lens)if(n)counts[n]++;let code=0;for(let n=1;n<=15;n++){code=(code+counts[n-1])<<1;next[n]=code;}for(let i=0;i<lens.length;i++)if(lens[i])maps[lens[i]][next[lens[i]]++]=i;return maps;}
  function sym(t){let k=0;for(let n=1;n<=15;n++){k=(k<<1)|read(1);const value=t[n][k];if(value!==undefined)return value;}throw Error("invalid Huffman code");}
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let end;do {end=read(1);let type=read(2);
    if(type===0){read(available%8);let n=read(16);if((n^65535)!==read(16))throw Error("bad length");grow(n);for(let j=0;j<n;j++)target[out++]=read(8);continue;}
    let lit,dist;if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=tree(Array(32).fill(5));}
    else if(type===2){const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],lens=Array(19).fill(0);for(let j=0;j<nc;j++)lens[order[j]]=read(3);const ct=tree(lens),ll=[];while(ll.length<nl+nd){const u=sym(ct);if(u<=15)ll.push(u);else{let v=u===16?ll[ll.length-1]:0,n=u===16?read(2)+3:u===17?read(3)+3:read(7)+11;if(v===undefined)throw Error("bad repeat");while(n--)ll.push(v);}}if(ll.length!==nl+nd)throw Error("oversize table");lit=tree(ll.slice(0,nl));dist=tree(ll.slice(nl));}else throw Error("bad deflate type");
    for(;;){let t=sym(lit);if(t===256)break;if(t<256){grow(1);target[out++]=t;continue;}let j=t-257;if(j>=lb.length)throw Error("bad length");const l=lb[j]+read(le[j]),d=sym(dist);if(d>=db.length)throw Error("bad distance");const how=db[d]+read(de[d]);if(how>out)throw Error("bad copy");grow(l);for(let i=0;i<l;i++){target[out]=target[out-how];out++;}}
  }while(!end);return target.slice(0,out);
}
function ascii(bytes){let s="";for(let i=0;i<bytes.length;i+=10000)s+=String.fromCharCode(...bytes.subarray(i,i+10000));return s;}
