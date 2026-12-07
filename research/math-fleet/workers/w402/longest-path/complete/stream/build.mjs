import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {unpackWire} from '../direct/packed/wire.mjs';
import {expandBank} from '../direct/packed/permutations.mjs';
import {verifyDirect} from '../direct/verify.mjs';
import {decode} from '../ground/generate.mjs';

function tree(values, magnitude) {
  const count = new Map(), codes = new Map(), edges = [];
  const symbol = x => magnitude ? Math.floor(Math.log2(x+1)) : x;
  for (const n of values) {const k=symbol(n);count.set(k,(count.get(k)??0)+1);}
  const forest=[...count].map(([k,n])=>({k,n,first:k}));
  if(!forest.length)forest.push({k:0,n:0,first:0});
  while(forest.length>1){
    forest.sort((a,b)=>a.n-b.n||a.first-b.first);
    const a=forest.shift(),b=forest.shift();
    forest.push({a,b,n:a.n+b.n,first:Math.min(a.first,b.first)});
  }
  function descend(node,c,width) {
    if('k' in node){codes.set(node.k,[c,width]);return node.k;}
    const at=edges.length/2;
    if(at>=128)throw Error('Huffman tree exceeds node width');
    edges.push(0,0);
    edges[2*at]=descend(node.a,2*c,width+1);
    edges[2*at+1]=descend(node.b,2*c+1,width+1);
    return 128+at;
  }
  if('k' in forest[0]) {const k=forest[0].k;edges.push(k,k);codes.set(k,[0,1]);}
  else descend(forest[0],0,0);
  return {table:edges.reduceRight((acc,b)=>256n*acc+BigInt(b),0n),symbol,codes};
}

const alphabet=Array.from({length:87},(_,i)=>String.fromCharCode(33+i)).filter(c=>c!=='"'&&c!=='\\').join('');
function armor(bytes){
  const pages=[];let page='';
  for(let i=0;i<bytes.length;i+=4){
    let word=0;for(let j=0;j<4;j++)word=256*word+(bytes[i+j]??0);
    let chars='';for(let j=0;j<5;j++){chars=alphabet[word%85]+chars;word=Math.floor(word/85);}
    page+=chars;if(page.length===1280){pages.push(page);page='';}
  }
  if(page)pages.push(page);
  return pages;
}

export function encode(order,data,rankBank){
  const steps=[],lanes=[[],[],[],[]];
  function take(row,lane,x){lanes[lane].push(x);row.push([lane,x]);}
  for(const [i,w] of data.tokens.entries()){
    const t=Number(w),tag=t%32,arg=Math.floor(t/32),row=[];
    if(tag===0){
      const delta=Math.floor(arg/16384),id=arg%16384,old=i-delta;
      take(row,0,23);take(row,1,old<=delta-1?2*old:2*(delta-1)+1);take(row,2,id);
    }else{
      const u=tag-1,ids=arg===0?[]:arg===16383?data.multiple.get(i):[arg-1];
      take(row,0,u+(ids.length>1?50:ids.length?26:2));
      if(ids.length>1)take(row,3,ids.length);
      for(const id of ids)take(row,3,id);
    }
    steps.push(row);
  }
  const books=lanes.map((v,i)=>tree(v,i!==0)),bytes=[];
  let width=0,word=0,wireBits=0;
  function bits(v,n){for(let k=n-1;k>=0;k--){word=2*word+((v>>k)&1);width++;wireBits++;if(width===8){bytes.push(word);width=0;word=0;}}}
  for(const row of steps)for(const [j,v] of row){const book=books[j],k=book.symbol(v);bits(...book.codes.get(k));if(j)bits(v+1-2**k,k);}
  if(width)bytes.push(word<<(8-width));
  const bankStart=bytes.length;for(const b of rankBank)bytes.push(b);
  const directory=bytes.length,offsets=[];
  let off=0,id=0;
  while(off<rankBank.length){
    if(id++%16===0)offsets.push(off);
    let b=rankBank[off++];const extra=b%2;
    while(b>=128)b=rankBank[off++];if(extra)off+=2;
  }
  if(off!==rankBank.length||id!==data.rows.length)throw Error('rank bank extent');
  for(const k of offsets){if(k>=65536)throw Error('directory extent');bytes.push(k>>>8,k&255);}
  return {order,bytes,wireBits,bankStart,directory,pages:armor(bytes),tables:books.map(b=>b.table)};
}

export function inspect(p,data,one){
  const seenWords=new Map();
  function byte(k){const i=Math.floor(k/4);
    if(!seenWords.has(i)){
      const page=p.pages[Math.floor(i/256)],start=5*(i%256);let a=0;
      for(const c of page.slice(start,start+5)){const v=c.charCodeAt(0);a=85*a+v-33-Number(v>34)-Number(v>92);}
      seenWords.set(i,a);
    }return Math.floor(seenWords.get(i)/2**(8*(3-k%4)))%256;}
  for(let i=0;i<p.bytes.length;i++)if(byte(i)!==p.bytes[i])throw Error('armor');
  function row(id){
    const slot=p.directory+2*Math.floor(id/16);let i=p.bankStart+256*byte(slot)+byte(slot+1);
    function field(){let a=0n,m=1n;for(let z=0;z<16;z++){const v=byte(i++);a+=BigInt(v%128)*m;if(v<128)return a;m*=128n;}throw Error('field');}
    for(let s=0;s<id%16;s++)if(field()%2n)i+=2;
    const f=field(),x=f%2n,n=x?byte(i++):p.order,s=x?byte(i++):p.order;
    return one(n,f/4n,Number((f/2n)%2n)).slice(0,s).reduceRight((a,v)=>32n*a+BigInt(v),0n);
  }
  for(let i=0;i<data.rows.length;i++)if(row(i)!==data.rows[i])throw Error('bank row '+i);
  let pos=0,embeddings=0,paths=0;const probes=[];
  const anchors=new Set([0,data.tokens.length-1,Math.floor(data.tokens.length/2),data.tokens.findIndex(x=>x%32n===0n),data.tokens.findIndex(x=>x/32n===16383n)]);
  function bit(){if(pos>=p.wireBits)throw Error('bit limit');const k=pos++;return (byte(k>>>3)>>>(7-k%8))&1;}
  function symbol(j){let at=0;for(let n=0;n<32;n++){
    const k=Number((p.tables[j]>>BigInt(8*(2*at+bit())))&255n);
    if(k>=128){at=k-128;continue;}if(!j)return k;
    let d=1;for(let q=0;q<k;q++)d=2*d+bit();return d-1;
  }throw Error('Huffman limit');}
  for(const [i,w] of data.tokens.entries()){
    const before=pos,t=Number(w),tag=t%32,arg=Math.floor(t/32),op=symbol(0);let expected;
    if(op===23){const r=symbol(1),a=Math.floor(r/2),old=r%2?i-1-a:a,id=symbol(2);
      if(tag!==0||old!==i-Math.floor(arg/16384)||id!==arg%16384)throw Error('back reference');
      expected='.copy '+old+' '+id;embeddings++;
    }else{const u=op>=50?op-50:op>=26?op-26:op-2,count=op>=50?symbol(3):Number(op>=26);
      const ids=Array.from({length:count},()=>symbol(3)),expectedIds=arg===16383?data.multiple.get(i):arg===0?[]:[arg-1];
      if(tag!==u+1||ids.join(',')!==expectedIds.join(','))throw Error('pivot');
      expected='.pivot '+u+' ['+ids.join(',')+']';paths+=count;}
    if(anchors.has(i))probes.push([i,before,pos,expected]);
  }
  if(pos!==p.wireBits)throw Error('extra bits');
  return {probes,embeddings,paths};
}

function one(size,rank,direct){
  let f=rank*4n+(direct?2n:0n);const data=[];
  do{const v=Number(f%128n);f/=128n;data.push(v+(f?128:0));}while(f);
  const bank=expandBank(size,Uint8Array.from(data)),out=[];
  let w=0,k=0,i=1;
  for(let j=0;j<size;j++){if(k<5){w|=bank[i++]<<k;k+=8;}out.push(w&31);w>>>=5;k-=5;}
  return out;
}
export function emit(p,data,checked){
  const tag=String(p.order).padStart(2,'0'),ns='W402.LongestPath.Stream.P'+tag;
  function select(lo,hi,level=0){if(hi===lo+1)return JSON.stringify(p.pages[lo]);
    const k=(lo+hi)>>>1,nl='\n'+' '.repeat(3+level);
    return '(if block < '+k+' then'+nl+select(lo,k,level+1)+nl+'else '+select(k,hi,level+1)+')';}
  const page='namespace '+ns+'\n\nprivate def page ('+(p.pages.length===1?'_':'block')+' : Nat) : String :=\n  '+select(0,p.pages.length)+'\n\ndef packet : Packet := ⟨page, '+p.bankStart+', '+p.directory+', '+p.tables.map(x=>'0x'+x.toString(16)).join(', ')+'⟩\n\n';
  const options='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n';
  const proofs=checked.probes.map(([i,b,a,step],k)=>['step'+k,'packet.step '+i+' '+b+' = ('+step+', '+a+')']);
  const ids=[...new Set([0,1,Math.floor(data.rows.length/2),data.rows.length-1])].filter(i=>i>=0&&i<data.rows.length);
  ids.forEach((id,j)=>proofs.push(['row'+j,'packet.row '+p.order+' '+id+' = 0x'+data.rows[id].toString(16)]));
  const codec='import WireStream\n\n'+page+options+proofs.map(([name,goal])=>'theorem '+name+' : '+goal+' := by decide +kernel').join('\n')+
    '\n\nend '+ns+'\n\n'+proofs.map(([name])=>'#print axioms '+ns+'.'+name).join('\n')+'\n';
  const source='import WireBridge\n\n'+page+'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : (packet.visit '+p.order+').isSome = true := by\n  decide +kernel\n\nend '+ns+'\n\n#print axioms '+ns+'.checked\n';
  return {source,codec,exports:proofs.length};
}
export function build(dir){
  mkdirSync(dir,{recursive:true});const all=[];
  for(let n=3;n<=21;n++){const tag=String(n).padStart(2,'0'),original=JSON.parse(readFileSync(new URL('../direct/packed/order'+tag+'.json',import.meta.url)));
    const ranks=Buffer.from(original.bank,'base64'),raw=unpackWire(Buffer.from(original.wire,'base64')),expanded=expandBank(n,ranks);
    const numerical=verifyDirect(n,raw,expanded),physical=decode(n,raw,expanded),p=encode(n,physical,ranks),check=inspect(p,physical,one),s=emit(p,physical,check);
    if(check.embeddings!==numerical.embeddings||check.paths!==numerical.paths||physical.tokens.length!==numerical.nodes)throw Error('numeric mismatch');
    writeFileSync(join(dir,'Packet'+tag+'.lean'),s.source);writeFileSync(join(dir,'Codec'+tag+'.lean'),s.codec);
    all.push({...numerical,stream_bytes:p.bytes.length,wire_bits:p.wireBits,codec_exports:s.exports,source_sha256:createHash('sha256').update(s.source).digest('hex'),codec_sha256:createHash('sha256').update(s.codec).digest('hex')});
  }
  return all;
}
if(process.argv[1]&&import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop()))console.log(JSON.stringify(build(process.argv[2]),null,2));
