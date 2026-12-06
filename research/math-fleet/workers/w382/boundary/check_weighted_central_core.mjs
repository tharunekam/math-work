/** Check the exact physical rows and integer arithmetic of the central-support certificate. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {exactCap23} from './raw_split.mjs';

function encodeTree(root){
 const bytes=[];
 function put(n){if(!Number.isSafeInteger(n)||n<0)throw Error('unsigned integer expected');do{const digit=n%128;n=Math.floor(n/128);bytes.push(digit+(n?128:0));}while(n);}
 function node(v){put(v.implied.length);v.implied.forEach(put);
   if(v.branch!==undefined){put(0);put(v.branch);node(v.excluded);node(v.included);}
   else if(v.conflict!==undefined){put(1);put(v.conflict);}
   else if(v.by_size){put(2);}
   else if(v.tiles){put(3);put(v.tiles.length);for(const[a,b,c,include]of v.tiles){put(a);put(b);put(c);put(Number(include));}}
   else{put(4);put(v.denom);put(v.cost);put(v.weights.length);for(const[i,k]of v.weights){put(i);put(k);}}
 }
 node(root);return Uint8Array.from(bytes);
}
function decodeTree(data){
 let pos=0;
 function get(){let v=0,m=1;for(;;){if(pos>=data.length||m>2**49)throw Error('invalid variable-length integer');const x=data[pos++];v+=(x&127)*m;if(x<128){if(m>1&&x===0)throw Error('nonminimal integer');return v;}m*=128;}}
 function node(){const implied=Array.from({length:get()},get), tag=get();
   if(tag===0)return {implied,branch:get(),excluded:node(),included:node()};
   if(tag===1)return {implied,conflict:get()};
   if(tag===2)return {implied,by_size:true};
   if(tag===3)return {implied,tiles:Array.from({length:get()},()=>[get(),get(),get(),get()===1])};
   if(tag!==4)throw Error('invalid tag');
   return {implied,denom:get(),cost:get(),weights:Array.from({length:get()},()=>[get(),get()])};
 }
 const out=node();if(pos!==data.length)throw Error('trailing certificate data');return out;
}

function validateBranchCertificate(certificate,small,ranks){
  const {core,rows,proof}=certificate,full=(1n<<45n)-1n,bit=j=>1n<<BigInt(j);
  const pop=x=>x.toString(2).replaceAll('0','').length, r=BigInt(core);
  let initial=0n;for(let a=0;a<45;a++)for(let d=1;a+3*d<90;d++)if(a+d>=45&&[1,2,3].every(k=>r&bit(a+k*d-45)))initial|=bit(a);
  if(initial!==BigInt(certificate.banned))throw Error('initial geometry');
  const left=full^initial,board=left|(r<<45n);
  const rules=rows.map(row=>{
    const [kind,a,d,n]=row.reason;let mask=0n,bound=0;
    if(kind==='point'){if(a<0||a>=45||!(left&bit(a)))throw Error('point outside');mask=bit(a);bound=1;}
    else if(kind==='ap'){
      if(a<0||a>=45||d<=0||a+3*d>=90)throw Error('invalid progression');
      let geometric=0n;
      for(let k=0;k<4;k++){const p=a+k*d;if(p<45)geometric|=bit(p);else if(!(r&bit(p-45)))throw Error('unsupplied right point');}
      mask=geometric&left;bound=pop(geometric)-1;
    } else if(kind==='interval'){
      if(a<0||a>=45||d<=0||n<4||n>45||a+(n-1)*d>=90)throw Error('invalid bounded interval');
      let enabled=0n,known=0;
      for(let j=0;j<n;j++){const p=a+j*d;if(board&bit(p)){enabled|=bit(j);if(p<45)mask|=bit(p);else known++;}}
      bound=(n<=20?small[Number(enabled)]:ranks[n])-known;
    }else throw Error('unknown physical rule');
    if(mask!==BigInt(row.mask)||bound!==row.cap)throw Error('inexact physical rule');
    return [mask,bound];
  });
  const counts={nodes:0,terminal:0,propagated:0,weighted:0,tiled:0,conflict:0,by_size:0};
  const index=i=>{if(!Number.isInteger(i)||!(i in rules))throw Error('row index');return rules[i];};
  function check(node,on,off){
    counts.nodes++;if(on&off)throw Error('inconsistent branch');
    for(const i of node.implied){const [mask,b]=index(i);if(pop(mask&on)!==b)throw Error('invalid propagation');off|=mask&~on;counts.propagated++;}
    const unknown=full&~(on|off),goal=20-pop(on);
    if(node.branch!==undefined){
      const j=node.branch;
      if(!Number.isInteger(j)||j<0||j>=45||!(bit(j)&unknown))throw Error('invalid physical split');
      check(node.excluded,on,off|bit(j));check(node.included,on|bit(j),off);return;
    }
    counts.terminal++;
    if(node.conflict!==undefined){const [k,b]=index(node.conflict);if(pop(k&on)<=b)throw Error('missing conflict');counts.conflict++;return;}
    if(node.by_size){if(pop(unknown)>=goal)throw Error('insufficient size bound');counts.by_size++;return;}
    if(node.tiles){
      let start=0,sum=0;
      for(const [a,stop,c,include]of [...node.tiles].reverse()){
        if(a!==start||stop<=a||stop-a>20)throw Error('tiling');
        const m=(1n<<BigInt(stop-a))-1n,u=(unknown>>BigInt(a))&m,k=(on>>BigInt(a))&m;
        const actual=include?small[Number(u|k)]-pop(k):small[Number(u)];
        if(c!==actual)throw Error('masked capacity');sum+=c;start=stop;
      }
      if(start!==45||sum>=goal)throw Error('tiling did not close');
      counts.tiled++;return;
    }
    const denom=node.denom;
    if(!Number.isSafeInteger(denom)||denom<=0)throw Error('bad denominator');
    const coverage=Array(45).fill(0);let total=0;
    for(const [i,weight]of node.weights){
      if(!Number.isSafeInteger(weight)||weight<=0)throw Error('bad multiplier');
      const [m,b]=index(i);total+=(b-pop(m&on))*weight;
      for(let j=0;j<45;j++)if(unknown&m&bit(j))coverage[j]+=weight;
    }
    for(let j=0;j<45;j++)if((unknown&bit(j))&&coverage[j]<denom)throw Error('uncovered free physical variable');
    if(total!==node.cost||total>=denom*goal)throw Error('dual objective');
    counts.weighted++;
  }
  check(proof,0n,initial);
  if(counts.nodes!==certificate.stats.nodes||counts.terminal!==certificate.stats.terminal)throw Error('check counters');
  return counts;
}

const file=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const info=JSON.parse(file('matrix/central-compatibility/core-1767.json'));
const packed=Buffer.from(file('matrix/central-compatibility/core-1767.varints.b64').trim(),'base64');
assert.equal(packed.length,info.certificate_bytes);
assert.equal(createHash('sha256').update(packed).digest('hex'),info.certificate_sha256);
const proof=decodeTree(packed);
assert.deepEqual(Buffer.from(encodeTree(proof)),packed);
const cap=exactCap23().subarray(0,2**20);
const ranks=JSON.parse(file('../census/maxima-through-45.json')).caps;
const result=validateBranchCertificate({...info,proof},cap,ranks);
assert.deepEqual(result,info.integer_replay);
console.log(JSON.stringify(result));
