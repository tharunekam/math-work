/** Store child references as per-layer signed deltas and encode them with unsigned LEB128. */
export function pack(dag) {
  const data=[];
  const num=x=>{if(!Number.isSafeInteger(x)||x<0)throw Error('invalid integer');while(x>=128){data.push(128+x%128);x=Math.floor(x/128);}data.push(x);};
  const signed=x=>num(x<0?-2*x-1:2*x);
  num(dag.zero_suppressed?1:0);for(const k of dag.order)num(k);
  for(const layer of dag.layers){
    num(layer.length);
    let first=0,second=0;
    for(const [a,b] of layer){signed(a-first);signed(b-second);first=a;second=b;}
  }
  num(dag.root);
  return Uint8Array.from(data);
}
export function unpack(data){
  let p=0;
  function num(){let n=0,shift=1;while(true){if(p>=data.length||shift>2**49)throw Error('invalid varint');
    const x=data[p++];n+=(x&127)*shift;if(x<128)return n;shift*=128;}}
  const signed=()=>{const n=num();return n%2?-(n+1)/2:n/2;};
  const z=num();if(z>1)throw Error('invalid mode');
  const order=Array.from({length:45},num),layers=[];
  for(let i=0;i<45;i++){let a=0,b=0;const rows=[];
    for(let n=num();n>0;n--){a+=signed();b+=signed();rows.push([a,b]);}layers.push(rows);}
  const root=num();if(p!==data.length)throw Error('trailing bytes');
  return {order,zero_suppressed:z===1,layers,root};
}