'use strict';
const fs=require('node:fs');
const path=require('node:path');



function halfRows(width, count) {
  const result=[];
  const ending=Array.from({length:width},(_,i)=>{
    const triples=[];
    for(let d=1;3*d<=i;d++)
      triples.push((1<<(i-d))|(1<<(i-2*d))|(1<<(i-3*d)));
    return triples;
  });
  function visit(i,mask,left) {
    if(left===0){result.push(mask);return;}
    if(width-i<left)return;
    visit(i+1,mask,left);
    if(ending[i].every(t=>(mask&t)!==t))visit(i+1,mask|(1<<i),left-1);
  }
  visit(0,0,count);
  return result;
}
function plane(rows,k) {
  const data=new Uint32Array(Math.ceil(rows.length/32));
  for(let j=0;j<rows.length;j++)if((rows[j]>>k)&1)data[j>>>5]|=1<<(j&31);
  let hex='';
  for(let i=data.length-1;i>=0;i--)hex+=data[i].toString(16).padStart(8,'0');
  return BigInt('0x'+(hex||'0'));
}
function fixedTrie(rows) {
  function build(lo,hi,from){
    if(hi-lo===1)return {word:rows[lo],lo,hi};
    let pos=from;
    while(((rows[lo]^rows[hi-1])&(1<<pos))===0)pos++;
    let left=lo,right=hi;
    while(left<right){const m=(left+right)>>>1;if(rows[m]&(1<<pos))right=m;else left=m+1;}
    const a=build(lo,left,pos+1),b=build(left,hi,pos+1);
    return {word:a.word&b.word,a,b};
  }
  return build(0,rows.length,0);
}
function physical(f,x,y){
  let mask=0n;
  for(let i=0;i<45;i++)if(((i%2===f?x:y)>>Math.floor(i/2))&1)mask|=1n<<BigInt(i);
  return mask;
}
function reverseWord(w,n) {let out=0;for(let i=0;i<n;i++)out=out*2+((w>>i)&1);return out;}
function reflect45(w) {let z=0n;for(let i=0;i<45;i++)z=z*2n+((w>>BigInt(i))&1n);return z;}
function oneMode(a,b,reflect=false) {
  const even=halfRows(23,a),odd=halfRows(22,b);
  const f=even.length<=odd.length?0:1;
  const originalRows=f===0?even:odd,cols=f===0?odd:even;
  const width=f===0?23:22;
  const rows=reflect ? originalRows.filter(w=>w<=reverseWord(w,width)) : originalRows;
  const planes=Array.from({length:f===0?22:23},(_,i)=>plane(cols,i));
  const guard=new Map();
  for(let d=1;3*d<45;d+=2)for(let start=0;start+3*d<45;start++){
    const on=[],off=[];
    for(let q=0;q<=3;q++){const i=start+d*q;(i%2===f?on:off).push(i>>1);}
    const key=(1<<on[0])|(1<<on[1]);
    guard.set(key,(guard.get(key)||0n)|(planes[off[0]]&planes[off[1]]));
  }
  const digits=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  function weight(n){let count=0;for(const ch of n.toString(16))count+=digits[parseInt(ch,16)];return count;}
  const orderedGuards=[...guard].map(([key,excluded])=>({key,excluded,count:weight(excluded)}))
    .sort((a,b)=>b.count-a.count||a.key-b.key);
  const words=[];
  let nodes=0,intersections=0;
  function visit(t,last,survivors){
    nodes++;
    const w=t.word;
    for(const {key,excluded:excludes} of orderedGuards) {
      if ((w&key)!==key || (last&key)===key)continue;
      intersections++;
      survivors&=~excludes;
      if(!survivors)return;
    }
    if(t.a){visit(t.a,w,survivors);visit(t.b,w,survivors);return;}
    while(survivors){
      const bit=survivors&-survivors,j=bit.toString(2).length-1;
      const y=cols[j],ownReverse=w===reverseWord(w,width);
      if(!reflect || !ownReverse || y<=reverseWord(y,45-width)){
        const word=physical(f,w,y);words.push(word);const mirror=reflect45(word);
        if(reflect && mirror!==word)words.push(mirror);
      }
      survivors-=bit;
    }
  }
  visit(fixedTrie(rows),0,(1n<<BigInt(cols.length))-1n);
  return {record:{even:a,odd:b,fixedParity:f,rows:rows.length,columns:cols.length,nodes,intersections,hits:words.length},words};
}
function free(word,n){
  for(let d=1;3*d<n;d++){
    const j=BigInt(d);
    if(word&(word>>j)&(word>>(2n*j))&(word>>(3n*j)))return false;
  }
  return true;
}
function extension(words){
  const multiplicity=new Map();let isolated=0,single=0;
  for(const word of words){
    let n=0;
    for(let i=0;i<45;i++){
      const b=1n<<BigInt(i);
      if(word&b)continue;
      const next=word|b;
      if(free(next,45)){n++;multiplicity.set(next,(multiplicity.get(next)||0)+1);}
    }
    if(n===0)isolated++;else if(n===1)single++;else throw Error('multiple extensions');
  }
  return {isolated,single,items:[...multiplicity].sort(([a],[b])=>a<b?-1:1)};
}
function opposite(fixed){
  const ending=Array.from({length:45},(_,i)=>{
    const triples=[];
    for(let d=1;3*d<=45+i;d++){
      let low=0,high=0,possible=true;
      for(let k=1;k<=3;k++){
        const j=45+i-k*d;
        if(j<45){if((fixed&(1n<<BigInt(j)))===0n)possible=false;}
        else if(j-45<22)low|=1<<(j-45);
        else high|=1<<(j-67);
      }
      if(possible)triples.push([low,high]);
    }
    return triples;
  });
  let worst=0,ways=0,nodes=0,witness=0n;
  function visit(start,lo,hi,k){
    nodes++;
    if(k>=worst){
      const mask=BigInt(lo)+(BigInt(hi)<<22n);
      if(k>worst){worst=k;ways=0;witness=mask;}
      if(mask<witness)witness=mask;
      ways++;
    }
    for(let i=start;i<45;i++){
      let safe=true;
      for(const [u,v] of ending[i])if((lo&u)===u&&(hi&v)===v){safe=false;break;}
      if(safe)visit(i+1,i<22?lo|(1<<i):lo,i>=22?hi|(1<<(i-22)):hi,k+1);
    }
  }
  visit(0,0,0,0);
  if(!free(fixed|(witness<<45n),90))throw Error('invalid witness');
  return {fixed:String(fixed),maximum:worst,ways,witness:String(witness),legalSubsets:nodes};
}
function symmetric45() {
  const results=[];
  for(const center of [false,true]){
    const edges=new Set();
    for(let d=1;3*d<45;d++)for(let start=0;start+3*d<45;start++){
      let mask=0,possible=true;
      for(let q=0;q<4;q++){
        const r=Math.abs(start+q*d-22);
        if(r===0){if(!center)possible=false;}else mask|=1<<(r-1);
      }
      if(possible)edges.add(mask);
    }
    const ending=Array.from({length:22},()=>[]);
    for(const m of edges){const pos=31-Math.clz32(m);ending[pos].push(m^(1<<pos));}
    const counts=Array(23).fill(0),witness=Array(23).fill(null);
    function visit(i,mask,k){
      if(i===22){counts[k]++;if(witness[k]===null)witness[k]=mask;return;}
      visit(i+1,mask,k);
      if(ending[i].every(t=>(mask&t)!==t))visit(i+1,mask|(1<<i),k+1);
    }
    visit(0,0,0);const high=counts.findLastIndex(n=>n>0);
    results.push({center,distinctClauses:edges.size,counts:counts.slice(0,high+1),maximum:2*high+Number(center),attainers:counts[high],distanceWitness:witness[high]});
  }
  return results;
}
function main(catalogue){
  const words=[],modes=[];
  for(let a=10;a<=14;a++){const out=oneMode(a,23-a);modes.push(out.record);words.push(...out.words);}
  const ordered=words.sort((a,b)=>a<b?-1:a>b?1:0);
  if(catalogue.length!==ordered.length||ordered.some((w,i)=>w!==catalogue[i]))throw Error('catalogue mismatch');
  const reflected=[],reflectionModes=[];
  for(let a=10;a<=14;a++){const out=oneMode(a,23-a,true);reflectionModes.push(out.record);reflected.push(...out.words);}
  reflected.sort((a,b)=>a<b?-1:a>b?1:0);
  if(reflected.length!==ordered.length||reflected.some((w,i)=>w!==ordered[i]))throw Error("reflected replay differs");
  if(ordered.some(word=>!free(word,45)))throw Error('invalid physical catalogue word');
  const ex=extension(ordered);
  return {modes,reflectionModes,symmetric:symmetric45(),coverage:words.length,isolated:ex.isolated,oneExtension:ex.single,
    saturated:ex.items.map(([fixed,deletions])=>({deletions,...opposite(fixed)}))};
}

function loadCatalogue(body) {
  const first='def catalogue : List Nat :=', last='def H1 : Prop';
  const a=body.indexOf(first),b=body.indexOf(last,a+first.length);
  if(a<0||b<0)throw Error('missing the canonical catalogue declaration');
  const words=Array.from(body.slice(a+first.length,b).matchAll(/\d+/g),m=>BigInt(m[0]));
  if(words.length!==2892)throw Error('expected the full 2892-entry parent catalogue');
  words.sort((a,b)=>a<b?-1:a>b?1:0);
  if(words.some((word,i)=>word<=0n||word>=(1n<<45n)||i>0&&word===words[i-1]))
    throw Error('invalid or duplicate parent word');
  return words;
}
const defaultParent=path.join(__dirname,'..','reductions','Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.R1.lean');
const catalogue=loadCatalogue(fs.readFileSync(process.argv[2]||defaultParent,'utf8'));
const actual=main(catalogue);
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'shared-counts.json'),'utf8'));
if(JSON.stringify(expected)!==JSON.stringify(actual))throw Error('shared replay differs from receipt');
console.log(JSON.stringify(actual,null,2));
