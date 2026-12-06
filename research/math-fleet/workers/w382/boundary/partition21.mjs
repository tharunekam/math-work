import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {numericTriple} from './prefix_maxima.mjs';

function bestPartition(mask,caps) {
  const bound=new Uint8Array(46), count=new Uint8Array(46), previous=new Uint8Array(46);
  const available=new Uint8Array(46);
  for(let j=1;j<=45;j++)available[j]=available[j-1]+(j>22?1:((mask>>>(j-1))&1));
  for(let j=1;j<=45;j++){
    let cost=46,pieces=46,from=0;
    for(let a=0;a<j;a++){
      const value=bound[a]+Math.min(caps[j-a],available[j]-available[a]),length=count[a]+1;
      if(value<cost||(value===cost&&length<pieces)){cost=value;pieces=length;from=a;}
    }
    bound[j]=cost;count[j]=pieces;previous[j]=from;
  }
  const cuts=[];
  for(let j=45;j>0;j=previous[j])cuts.push(j-previous[j]);
  cuts.reverse();return {bound:bound[45],pieces:cuts};
}

/** Prefix minima and the best continuation by an unrestricted final window. */
function prefixPrices(caps) {
  const prefixes=[new Uint8Array([0])];
  let tails=new Uint8Array([caps[45]]);
  for(let width=1;width<=22;width++){
    const half=2**(width-1),p=new Uint8Array(2*half),t=new Uint8Array(2*half);
    for(let mask=0;mask<t.length;mask++){
      let value=prefixes[width-1][mask&(half-1)]+Number(mask>=half);
      for(let length=2;length<=width;length++){
        const prior=width-length;
        value=Math.min(value,prefixes[prior][mask&((1<<prior)-1)]+caps[length]);
      }
      p[mask]=value;
      t[mask]=Math.min(tails[mask&(half-1)],value+caps[45-width]);
    }
    prefixes.push(p);tails=t;
  }
  return tails;
}

const read=path=>readFileSync(new URL(path,import.meta.url));
const root='../census/population21/';
const corpus=JSON.parse(read(root+'manifest.json')), spec=JSON.parse(read('partition21.json'));
const caps=JSON.parse(read('../census/maxima-through-45.json')).caps;
const prices=prefixPrices(caps),ban=numericTriple();
const permitted=new Map(), byParts=new Map(), partitions=[];
const hist=Array(25).fill(0),unpacked=createHash('sha256'),accepted=createHash('sha256'),assign=createHash('sha256');
const field=Buffer.alloc(8);
function add(hash,value){field.writeBigUInt64LE(BigInt(value));hash.update(field);}
let last=0,count=0,covered=0;
for(const chunk of corpus.chunks){
  const bytes=read(root+chunk.name);
  assert.equal(bytes.length,chunk.bytes);assert.equal(createHash('sha256').update(bytes).digest('hex'),chunk.sha256);
  assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),chunk.blob);
  assert.equal(last,chunk.prior);assert.equal(count,chunk.first);
  let delta=0,scale=1;
  for(const byte of bytes){
    delta+=(byte&127)*scale;
    if(byte>=128){scale*=128;continue;}
    assert(delta>0);last+=delta;delta=0;scale=1;count++;add(unpacked,last);
    const available=(2**22-1)^ban(last),price=prices[available];
    hist[price]++;
    if(price>19)continue;
    covered++;add(accepted,last);
    if(permitted.has(available))continue;
    const cut=bestPartition(available,caps);assert.equal(cut.bound,price);
    const key=cut.pieces.join(',');
    if(!byParts.has(key)){byParts.set(key,partitions.length);partitions.push(cut.pieces);}
    permitted.set(available,byParts.get(key));
  }
  assert.equal(scale,1);assert.equal(last,chunk.last);assert.equal(count,chunk.stop);
}
assert.equal(unpacked.digest('hex'),corpus.unpacked_uint64_le_sha256);
assert.equal(accepted.digest('hex'),spec.word_digest);
assert.deepEqual(hist,spec.histogram);assert.equal(count,spec.whole21);
assert.equal(covered,spec.covered);assert.equal(permitted.size,spec.distinct_available);
const pairs=[...permitted].sort((a,b)=>a[0]-b[0]);
for(const [a,i] of pairs){add(assign,a);add(assign,i);}
assert.equal(assign.digest('hex'),spec.availability_assignment_digest);
assert.equal(partitions.length,57);
writeFileSync(process.argv[2],JSON.stringify({pairs,partitions,covered})+'\n');
console.log(JSON.stringify({count,covered,availability:pairs.length,partitions:partitions.length}));
