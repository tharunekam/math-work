export function encodeFast(original,units,embeddingMasks){
  const bytes=original.instructions,tags=[],payload=[],tagMap=new Map(),rankFrequency=new Map();
  const take=(input,s)=>{let n=0n;for(let k=0;k<10;k++){if(s.p>=input.length)throw Error('truncated varint');const b=input[s.p++];n+=BigInt(b&127)<<BigInt(7*k);if(b<128)return n;}throw Error('overlong');};
  const emit=(dst,v)=>{let x=BigInt(v);while(x>=128n){dst.push(Number(x&127n)|128);x>>=7n;}dst.push(Number(x));};
  const hex=s=>BigInt('0x'+s);
  const pack=(words,bits)=>{let live=0,remain=0,out=[];for(let x of words){let y=BigInt(x);if(y<0n||y>=(1n<<BigInt(bits)))throw Error('packed width');for(let j=0;j<bits;){const cnt=Math.min(8-remain,bits-j);live|=Number(y&((1n<<BigInt(cnt))-1n))<<remain;y>>=BigInt(cnt);remain+=cnt;j+=cnt;if(remain===8){out.push(live);live=0;remain=0;}}}if(remain)out.push(live);return out;};
  const atWidth=(a,offset,n)=>{let v=0n;for(let k=0;k<n;k++)v|=BigInt((a[(offset+k)>>3]>>((offset+k)&7))&1)<<BigInt(k);return v;};
  const tally=(m,x)=>m.set(x,1+(m.get(x)||0));
  const unitRows=[];let imageAt=0,pos=0;
  for(const u of units){let s={p:u.begin},actions=[];for(let j=0;j<u.nodes;j++){let t=bytes[s.p++],d=null,rank=null,mask=null;if(t===23||t===24||t===25){d=take(bytes,s);if(t!==23){rank=take(bytes,s);const row=embeddingMasks[imageAt++];if(rank!==hex(row[2]))throw Error('physical image rank');mask=row[3];tally(rankFrequency,mask);}}tally(tagMap,t);actions.push({t,d,mask});}if(s.p!==u.begin+u.length)throw Error('unit length');unitRows.push(actions);}
  if(imageAt!==embeddingMasks.length)throw Error('image count');
  const tagOrder=[...tagMap].sort((a,b)=>b[1]-a[1]||a[0]-b[0]).map(x=>x[0]),tagIds=new Map(tagOrder.slice(0,31).map((v,i)=>[v,i]));
  const shapes=[...rankFrequency].sort((a,b)=>b[1]-a[1]||(hex(a[0])<hex(b[0])?-1:1)).map(x=>x[0]);const ids=new Map(shapes.map((s,i)=>[s,i]));
  const fields=[[0,10],[10,15],[15,21]],pieces=fields.map(([a,b])=>{const width=5*(b-a),mask=(1n<<BigInt(width))-1n;const values=[...new Set(shapes.map(s=>((hex(s)>>BigInt(5*a))&mask).toString(16)))].sort((x,y)=>hex(x)<hex(y)?-1:1),ix=new Map(values.map((x,i)=>[x,i]));return {a,b,width,indexBits:Math.ceil(Math.log2(values.length)),values,ix,mask};});
  const entries=shapes.map(s=>{const m=hex(s);let entry=0n,bit=0;for(const field of pieces){const chunk=(m>>BigInt(5*field.a))&field.mask;entry|=BigInt(field.ix.get(chunk.toString(16)))<<BigInt(bit);bit+=field.indexBits;}return entry;});
  const entriesBytes=pack(entries,30),fieldsBytes=pieces.map(f=>pack(f.values.map(hex),f.width));
  for(const [i,s] of shapes.entries()){const row=atWidth(entriesBytes,30*i,30);let full=0n,shift=0;for(let h=0;h<pieces.length;h++){const f=pieces[h],id=Number((row>>BigInt(shift))&((1n<<BigInt(f.indexBits))-1n));full|=atWidth(fieldsBytes[h],f.width*id,f.width)<<BigInt(5*f.a);shift+=f.indexBits;}if(full!==hex(s))throw Error('physical map dictionary');}
  const headers=[],header=(start,shape,position)=>{let h=BigInt(start)|(BigInt(shape)<<17n)|(BigInt(position)<<31n);if(start>=131072||position>=131072||shape>=16384)throw Error('header range');for(let k=0;k<6;k++)headers.push(Number((h>>BigInt(8*k))&255n));};
  for(let i=0;i<=units.length;i++){const h=atWidth(original.units,48*i,48),root=Number((h>>17n)&16383n);header(payload.length,root,pos);if(i===units.length)break;for(let {t,d,mask} of unitRows[i]){const c=tagIds.get(t)??31;tags.push(c);if(c===31)payload.push(t);if(d!==null)emit(payload,d);if(mask!==null)emit(payload,ids.get(mask));pos++;}}
  let tagLookup=0n;for(let j=0;j<31;j++)tagLookup|=BigInt(tagOrder[j])<<BigInt(6*j);
  return {bytes:{instructions:payload,units:headers,roots:original.roots,retained:original.retained,tags:pack(tags,5),entries:entriesBytes,first:fieldsBytes[0],middle:fieldsBytes[1],last:fieldsBytes[2]},tagLookup:tagLookup.toString(16),fields:pieces.map(f=>({range:[f.a,f.b],width:f.width,indexBits:f.indexBits,cardinality:f.values.length})),masks:shapes.length,tagOrder:tagOrder.slice(0,31),nodes:pos,images:imageAt};
}
