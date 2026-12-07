import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {packWords} from './pack.mjs';
import {originalImages} from '../packed-images/original-images.mjs';
import {encodeFast} from '../packed-images/encode.mjs';
import {replayFast} from '../packed-images/reader.mjs';

const close=function close(im,k=21){const p=im.slice(),incoming=new Array(k).fill(-1);for(let i=0;i<im.length;i++){if(incoming[im[i]]!==-1)throw Error('non-injection');incoming[im[i]]=i}for(let end=im.length;end<k;end++){let first=end;while(incoming[first]!==-1)first=incoming[first];p[end]=first}if(p.length!==k||new Set(p).size!==k)throw Error('not a permutation');return p};
const swaps=function swaps(p){let out=[],seen=new Set;for(let i=0;i<p.length;i++){if(seen.has(i))continue;let chain=[];for(let j=i;!seen.has(j);j=p[j]){seen.add(j);chain.push(j)}for(let j=1;j<chain.length;j++)out.push([i,chain[j]])}let check=Array.from(p,(_,i)=>i);for(let[a,b]of out){check=check.map(v=>v===a?b:v===b?a:v)}if(check.some((v,i)=>v!==p[i]))throw Error('wrong swap order');return out};
const read=path=>fs.readFileSync(new URL(path,import.meta.url),'utf8');
const old=Object.fromEntries(['instructions','units','roots','retained'].map(key=>[key,Array.from(Buffer.from(read('../block-certificate/'+key+'.hex').trim(),'hex'))]));
function header(i){let h=0;for(let j=5;j>=0;j--)h=h*256+old.units[6*i+j];return {start:h%131072,position:Math.floor(h/2147483648)};}
const units=Array.from({length:1063},(_,i)=>{
  const lo=header(i),hi=header(i+1);
  return {begin:lo.start,length:hi.start-lo.start,position:lo.position,nodes:hi.position-lo.position};
});
const maps=[];
originalImages(old,units.length,(s,n,rank,image)=>{
  let mask=0n;
  for(let i=0;i<s;i++)mask|=BigInt(i^image[i])<<BigInt(5*i);
  maps.push([s,n,rank.toString(16),mask.toString(16)]);
});
const data=encodeFast(old,units,maps),groups=new Map();
replayFast(data.bytes,units.length,data,{embedding(s,g,image,id){
  const old=groups.get(id);
  if(!old)groups.set(id,{uses:1,domain:image.slice()});
  else {old.uses++;if(image.length>old.domain.length)old.domain=image.slice();}
}});
const words=Array.from({length:groups.size},(_,id)=>swaps(close(groups.get(id).domain)));
const transfer=(bits,mask,distance)=>{
  const changed=(bits^(bits>>distance))&mask;
  return bits^changed^(changed<<distance);
};
const stripes=Array.from({length:22},(_,i)=>1n<<BigInt(22*i)).reduce((a,b)=>a|b,0n);
const packed=g=>g.reduce((bits,row,i)=>bits|(BigInt(row)<<BigInt(22*i)),0n);
const fixed={references:0,matrix_swaps:0,source_bits_in_square:0,domain_masks_inside:0,
  independent_matrix_equalities:0,positive_subsets:0,marks_fixed:0,marks_exchanged:0,scalar_edges:0};
replayFast(data.bytes,units.length,data,{embedding(s,g,image,id){
  const small=packed(s),large=packed(g),m=s.length,limit=(1n<<BigInt(m))-1n;
  let square=0n,moved=small,domain=limit;
  for(let i=0;i<m;i++)square|=limit<<BigInt(22*i);
  for(const[a,b]of words[id]){
    const distance=BigInt(b-a);
    if(a>=b)throw Error('unoriented transposition');
    moved=transfer(transfer(moved,stripes<<BigInt(a),distance),4194303n<<BigInt(22*a),22n*distance);
    domain=transfer(domain,1n<<BigInt(a),distance);
    fixed.matrix_swaps++;
  }
  let scalar=0n;
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(s[i]&(1<<j)){
    scalar|=1n<<BigInt(22*image[i]+image[j]);fixed.scalar_edges++;
  }
  if((small&square)!==small || (domain>>BigInt(g.length))!==0n || moved!==scalar ||
      (moved&large)!==moved)throw Error('bit-exact physical graph transport '+id);
  fixed.references++;fixed.source_bits_in_square++;fixed.domain_masks_inside++;
  fixed.independent_matrix_equalities++;fixed.positive_subsets++;
  if(image[0]===0)fixed.marks_fixed++;else fixed.marks_exchanged++;
}});
const expected=JSON.parse(read('./physical.json'));
if(JSON.stringify(fixed)!==JSON.stringify(expected.verified))throw Error('relabel census changed');
const canonical=JSON.stringify(words)+'\n';
const digest=createHash('sha256').update(canonical).digest('hex');
if(digest!==expected.word_sha256)throw Error('transposition words changed');
console.log(JSON.stringify({checked:fixed,word_sha256:digest}));

const layout=packWords(words.map((steps,id)=>({steps,uses:groups.get(id).uses})));
const scheme=JSON.parse(read('./encoding.json')).encoding;
const encoded=(bytes)=>Buffer.from(bytes).toString('hex')+'\n';
for(const[name,values,sha] of [['word-headers',layout.entries,scheme.header_hex_sha256],['word-pool',layout.book,scheme.book_hex_sha256]]){
 const text=encoded(values);
 if(text!==read('./'+name+'.hex')||createHash('sha256').update(text).digest('hex')!==sha)throw Error('packed swaps differ '+name);
}
if(layout.width!==scheme.header_bits_per_map||layout.high!==scheme.triangular_high_hex)throw Error('packed swap decoder');
