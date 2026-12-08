/** Independent finite replay of the W382 H3 interval and affine continuation witnesses. */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function exactCapacities() {
  const maxima=[0],witnesses=[0],nodes=[0];
  for(let width=1;width<=29;width++){
    const upper=maxima[width-1]+1;
    let calls=0;
    function seek(mask,index,needed) {
      calls++;
      if(needed===0)return mask;
      const remaining=width-index;
      if(remaining===0||needed>(remaining===width?upper:maxima[remaining]))return null;
      const withBit=mask|(1<<index);
      let d=1;
      for(;3*d<=index;d++)if((withBit & (withBit>>>d) & (withBit>>>(2*d)) & (withBit>>>(3*d)))!==0)break;
      if(3*d>index){const added=seek(withBit,index+1,needed-1);if(added!==null)return added}
      return seek(mask,index+1,needed);
    }
    const improved=seek(0,0,upper);
    if(improved!==null){maxima.push(upper);witnesses.push(improved)}
    else {maxima.push(upper-1);witnesses.push(witnesses[width-1])}
    nodes.push(calls);
  }
  return {maxima,witnesses,nodes};
}

function replayDuals(source) {
  const cap = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17];
  const bank = new Set([4,7,12,14,16,18,20,22,24,26,29]);
  const denominators = [1,2,3,4,6,8,10,12,16,24,40,60,120,240,10000];
  function bitsWord(n) {return {bits:n,pop(width){const w=BigInt(width);const x=this.bits & ((1n<<w)-1n);this.bits >>= w;return Number(x)}}}
  function table(name) {
    const hit=source.match(new RegExp(`private def ${name} : Prefix := \\(readPrefix (\\d+) (\\d+) (0x[0-9a-f]+)\\)\\.1`));
    if(!hit) throw Error("unbound prefix "+name);
    const width=Number(hit[1]), stream=bitsWord(BigInt(hit[3]));
    function walk(depth) {
      const tag=stream.pop(1);
      if(tag===1) return stream.pop(width);
      if(depth===0) throw Error("unterminated prefix");
      return [walk(depth-1),walk(depth-1)];
    }
    const tree=walk(Number(hit[2]));
    if(stream.bits!==0n)throw Error("extra prefix bits");
    return tree;
  }
  const geometry=table("geometry"),weights=table("weights");
  function symbol(tree, data) {
    while(Array.isArray(tree))tree=tree[data.pop(1)];
    return tree;
  }
  function readNat(data,fuel) {
    let result=0,place=1;
    for(let i=0;i<fuel;i++) {
      const digit=data.pop(6);
      result+=place*(digit%32);
      if(digit<32)return result;
      place*=32;
    }
    throw Error("truncated variable-length natural");
  }
  const words=[],margins=new Map(),tailValues=new Map(),packetTailValues=new Map();
  let dualRows=0,dualLeaves=0,branchNodes=0,maxDepth=0,maxWindowRows=0;
  function checkCertificate(data,yes,no,level) {
    maxDepth=Math.max(maxDepth,level);
    if(level===8)throw Error("fuel exhausted");
    if(data.pop(1)===1) {
      const index=45+data.pop(6);
      if(index>=90)throw Error("outside physical upper half");
      branchNodes++;
      const bit=1n<<BigInt(index);
      checkCertificate(data,yes|bit,no,level+1);
      checkCertificate(data,yes,no|bit,level+1);
      return;
    }
    const denominator=denominators[data.pop(4)];
    const rowCount=data.pop(7);
    const coefficients=Array(90).fill(0);
    let cost=0;
    if(denominator===undefined)throw Error("invalid denominator");
    for(let i=0;i<rowCount;i++) {
      const key=symbol(geometry,data),encodedWeight=denominator===1?1:symbol(weights,data);
      const weight=encodedWeight===0?denominator:encodedWeight;
      const a=key%90,d=(Math.floor(key/90)%29)+1,k=Math.floor(key/2610)+1;
      if(!bank.has(k)||a+(k-1)*d>=90)throw Error("outside window bank");
      cost+=weight*cap[k];
      for(let site=a,j=0;j<k;j++,site+=d)coefficients[site]+=weight;
    }
    let slack=0,bonus=0;
    for(let i=0;i<90;i++) {
      if(((no>>BigInt(i))&1n)===0n)slack+=Math.max(0,denominator-coefficients[i]);
      if(((yes>>BigInt(i))&1n)===1n)bonus+=Math.max(0,coefficients[i]-denominator);
    }
    const margin=41*denominator+bonus-cost-slack;
    if(margin<=0)throw Error("nonpositive dual gap");
    margins.set(margin,(margins.get(margin)||0)+1);
    dualRows+=rowCount;
    dualLeaves++;
    maxWindowRows=Math.max(maxWindowRows,rowCount);
  }
  const mask=(1n<<45n)-1n;
  const packets=[...source.matchAll(/\(certifiedLeaf (\d+) (0x[0-9a-f]+)\)/g)];
  for(const row of packets) {
    let word=0;
    const data=bitsWord(BigInt(row[2]));
    for(let i=0;i<Number(row[1]);i++) {
      word+=readNat(data,10);
      const width=readNat(data,4);
      const n=BigInt(width),payload=data.bits&((1n<<n)-1n);data.bits>>=n;
      const chosen=BigInt(word);
      if(chosen>mask||chosen.toString(2).replaceAll("0","").length!==23)throw Error("invalid physical 23-subset "+word);
      const proof=bitsWord(payload);
      checkCertificate(proof,chosen,mask^chosen,0);
      tailValues.set(proof.bits.toString(),(tailValues.get(proof.bits.toString())||0)+1);
      words.push(word);
    }
    packetTailValues.set(data.bits.toString(),(packetTailValues.get(data.bits.toString())||0)+1);
  }
  if(packets.length!==121||new Set(words).size!==words.length)throw Error("nonunique or missing physical board");
  for(const w of words){const b=BigInt(w);for(let d=1n;d<=14n;d++){if((b & (b>>d) & (b>>(2n*d)) & (b>>(3n*d)))!==0n)throw Error('4-progression in listed board')}}
  return {words,verifiedDualPackets:packets.length,distinctRank23Boards:words.length,minimumBoard:Math.min(...words),maximumBoard:Math.max(...words),weightedAffineRows:dualRows,terminalInequalities:dualLeaves,splitBranches:branchNodes,maximumBranchDepth:maxDepth,maximumRowsPerInequality:maxWindowRows,minimumStrictMargin:Math.min(...margins.keys()),maximumStrictMargin:Math.max(...margins.keys()),payloadTails:Object.fromEntries(tailValues),wholePacketTails:Object.fromEntries(packetTailValues),margins:Object.fromEntries([...margins].sort((a,b)=>a[0]-b[0]))};
}

function enumerateRank23(knownWords, options={}) {
  const listed=new Set(knownWords),actual=new Set(),summaries=[];
  const pop=new Uint8Array(1<<23);
  const free=new Uint8Array(1<<23);
  free[0]=1;
  for(let word=1;word<free.length;word++){
    pop[word]=1+pop[word&(word-1)];
    if(!free[word&(word-1)])continue;
    let d=1;
    for(;d<=7;d++)if(word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d)))break;
    if(d===8)free[word]=1;
  }
  const factors=Array.from({length:23},(_,i)=>4**i);
  function spread(w){let v=0;while(w){const bit=w&-w;v+=factors[31-Math.clz32(bit)];w^=bit}return v}
  for(const p of [0,1]) {
    const n=23-p,m=22+p,q=1-p;
    const cross=[];
    for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){
      let fixed=[],moving=[];
      for(let j=a;j<=a+3*d;j+=d) {
        if((j%2)===p)fixed.push(1<<((j-p)/2));
        else moving.push(1<<((j-q)/2));
      }
      cross.push([fixed[0]|fixed[1],moving[0],moving[1]]);
    }
    const local={parity:p,crossProgressions:cross.length,seeds:{},searchNodes:0,solutions:0,maximumDepth:0};
    const adj=new Int32Array(m);
    const all=(1<<m)-1;
    let wholeSeed,expected,seedCount=0;
    function search(allowed,chosen,need,depth) {
      local.searchNodes++;
      if(need===0){
        const word=wholeSeed+spread(chosen)*(1<<q);
        if(!listed.has(word))throw Error("physical rank-23 board has no dual witness: "+word);
        if(actual.has(word))throw Error("duplicate physical completion: "+word);
        actual.add(word);local.solutions++;
        local.maximumDepth=Math.max(local.maximumDepth,depth);return;
      }
      if(pop[allowed]<need)return;
      let options=allowed,bestBit=0,bestCount=-1;
      while(options){const bit=options&-options;options^=bit;const v=31-Math.clz32(bit);
        const score=pop[allowed&adj[v]];
        if(score>bestCount){bestCount=score;bestBit=bit}
      }
      const rest=allowed^bestBit,v=31-Math.clz32(bestBit);
      if(pop[rest]>=need)search(rest,chosen,need,depth+1);
      if(free[chosen|bestBit])search(rest&~adj[v],chosen|bestBit,need-1,depth+1);
    }
    for(let seed=0;seed<1<<n;seed++){
      if(!free[seed]||pop[seed]<12)continue;
      expected=23-pop[seed];
      if(expected>m)continue;
      if(options.seedsPerParity&&seedCount>=options.seedsPerParity)break;
      seedCount++;
      local.seeds[pop[seed]]=(local.seeds[pop[seed]]||0)+1;
      wholeSeed=spread(seed)*(1<<p);
      adj.fill(0);
      for(const [fixed,u,v] of cross)if((seed&fixed)===fixed){
        adj[31-Math.clz32(u)]|=v;
        adj[31-Math.clz32(v)]|=u;
      }
      search(all,0,expected,0);
    }
    summaries.push(local);
  }
  if(!options.seedsPerParity&&actual.size!==listed.size)throw Error("unused or missing claimed rank-23 board");
  return {summaries,uniquePhysicalCompletions:actual.size,listedCount:listed.size};
}

const source = readFileSync(process.argv[2], "utf8");
const sha256 = createHash("sha256").update(source).digest("hex");
if (sha256 !== "38178ede5da862bbe87ff4c75ae90a98ebce9e88287045cd2865d6c841c5fdb6") {
  throw Error("Unexpected candidate hash");
}
const interval = exactCapacities();
const capacities = JSON.parse(source.match(/^abbrev capacities : List Nat := (\[.*\])$/m)[1]);
if (JSON.stringify(interval.maxima) !== JSON.stringify(capacities)) {
  throw Error("A finite affine bank capacity differs from the independent extremal search");
}
const { words, ...affine } = replayDuals(source);
const coverage = enumerateRank23(words);
const report = { sourceSha256: sha256, interval, affine, coverage };
process.stdout.write(JSON.stringify(report, null, 2) + "\n");
