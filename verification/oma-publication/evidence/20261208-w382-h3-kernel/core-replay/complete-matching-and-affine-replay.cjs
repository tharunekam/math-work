// Run with Node.js and the immutable H3 candidate path as the sole argument.
// All calculations use integers, exact bit shifts, or comparisons of exactly represented small integers.
// The 90-point upper-bound capacity bank is the width-29 bank checked by the companion Lean receipt.
const fs = require('node:fs');
const crypto = require('node:crypto');

function verifyProfiles(source) {
  function binomial(n,k) {
    if (k<0 || k>n) return 0;
    let r=1;
    for(let j=1;j<=k;j++) r=(r*(n-j+1))/j;
    return r;
  }
  function gamma(bits) {
    let n=0;
    while(n<48 && ((bits>>BigInt(n))&1n)===0n) n++;
    const t=bits>>BigInt(n+1), bit=1n<<BigInt(n);
    return [Number(bit+(t&(bit-1n))),t>>BigInt(n)];
  }
  function unpackWords(parity,count,before,seed) {
    let stream=seed, prior=before;
    const out=[];
    const left=Math.floor((23+parity)/2),right=Math.floor((22+parity)/2);
    for(let j=0;j<count;j++) {
      let delta,extra,encoded;
      [delta,stream]=gamma(stream);
      prior+=delta;
      [extra,stream]=gamma(stream);
      const missing=extra-1+left-right, choices=binomial(left,missing);
      const width=choices<=1?0:Math.ceil(Math.log2(choices));
      const rank=Number(stream & ((1n<<BigInt(width))-1n));
      if(rank>=choices) throw Error("matching subset rank exceeds number of choices");
      stream>>=BigInt(width);
      [encoded,stream]=gamma(stream);
      out.push(prior-1);
    }
    if(stream!==0n) throw Error("unconsumed high payload");
    return out;
  }
  function population(x) {
    x-= (x>>>1)&0x55555555;
    x= (x&0x33333333)+((x>>>2)&0x33333333);
    x=(x+(x>>>4))&0x0f0f0f0f;
    return Math.imul(x,0x01010101)>>>24;
  }
  function free(word,span) {
    for(let d=1;3*d<span;d++) {
      if((word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d)))!==0) return false;
    }
    return true;
  }
  const sets={};
  let key=null;
  for(const line of source.split("\n")) {
    const group=line.match(/private def (even|odd)(12|13|14)Group(\d+) : List \(Checked/);
    if(group){key=group[1]+group[2];if(!(key in sets))sets[key]={words:[],blocks:0,groups:0};sets[key].groups++;continue;}
    const block=line.match(/^\s*checkedBlock (\d+) (\d+) (0x[0-9a-f]+)/);
    if(!block)continue;
    if(!key)throw Error("packet outside known family");
    sets[key].words.push(...unpackWords(key.startsWith("odd")?1:0,Number(block[1]),Number(block[2]),BigInt(block[3])));
    sets[key].blocks++;
  }
  const report=[];
  for(const [family,record] of Object.entries(sets)) {
    const n=family.startsWith("odd")?22:23,k=Number(family.slice(-2)),words=record.words;
    let expected=0;
    for(let word=0;word<2**n;word++) {
      if(population(word)!==k || !free(word,n))continue;
      if(words[expected]!==word) throw Error(`${family}: at index ${expected}, catalog ${words[expected]}, exhaustive ${word}`);
      expected++;
    }
    if(expected!==words.length)throw Error(`${family}: extra ${words.length-expected} masks`);
    report.push({family, span:n,population:k,packet_groups:record.groups,packed_blocks:record.blocks,mask_count:expected,first_mask:words[0],last_mask:words[words.length-1]});
  }
  return report;
}

function readBoardIndex(source, inspect = null) {
  function variable(fuel,stream) {
    if(!fuel)return [0,0n];
    const chunk=Number(stream&63n);
    if(chunk<32)return [chunk,stream>>6n];
    const [rest,tail]=variable(fuel-1,stream>>6n);
    return [chunk-32+32*rest,tail];
  }
  const groups=new Map(), accepted=new Set();
  function parse(text) {
    const tokens=text.match(/0x[0-9a-f]+|certifiedFork|certifiedLeaf|shelfGroup\d+|\d+/g);
    let pos=0;
    function node() {
      const symbol=tokens[pos++];
      if(symbol==="certifiedLeaf"){
        let count=Number(tokens[pos++]),stream=BigInt(tokens[pos++]),word=0;
        const rows=[];
        for(let j=0;j<count;j++){
          let delta,sz;[delta,stream]=variable(10,stream);
          [sz,stream]=variable(4,stream);
          const payload = stream & ((1n << BigInt(sz)) - 1n);
          stream >>= BigInt(sz);
          if(!delta)throw Error("duplicate shelf mask");
          word+=delta;rows.push(word);
          if (inspect) inspect(word, payload);
          if(accepted.has(word))throw Error("repeated shelf mask");
          accepted.add(word);
        }
        if(stream!==0n)throw Error("unconsumed shelf bits");
        return {min:rows[0],max:rows[rows.length-1],count,leaves:1};
      }
      if(symbol==="certifiedFork"){
        const pivot=Number(tokens[pos++]),a=node(),b=node();
        if(a.max>pivot||b.min<=pivot)throw Error("wrong pivot "+pivot);
        return {min:a.min,max:b.max,count:a.count+b.count,leaves:a.leaves+b.leaves};
      }
      const subtree=groups.get(symbol);if(!subtree)throw Error("unresolved "+symbol);
      return subtree;
    }
    const tree=node();
    if(pos!==tokens.length)throw Error("unconsumed topology");
    return tree;
  }
  const lines=source.split("\n");
  let terminal;
  for(let j=0;j<lines.length;j++){
    let g=lines[j].match(/^private def (shelfGroup\d+) :/);
    if(g){groups.set(g[1],parse(lines[j+1]));continue;}
    if(lines[j].startsWith("private def checkedShelf :"))terminal=parse(lines[j+1]);
  }
  if(!terminal||terminal.count!==accepted.size)throw Error("unreferenced groups");
  return {accepted,terminal};
}

function checkMatchingPrograms(source,onlyFamily,readBoardIndex) {
  const {accepted,terminal}=readBoardIndex(source);
  const tracedLeaves=new Set(),totals={profiles:0,visits:0,leaves:0,valid_groups:0};
  const progressions=Array.from({length:45},()=>[]);
  for(let d=1;3*d<45;d++) for(let a=0;a+3*d<45;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    let lo=0,hi=0;
    for(const j of sites){if(j<32)lo|=1<<j;else hi|=1<<(j-32);}
    for(const j of sites)progressions[j].push([lo,hi]);
  }
  const choose=(n,k)=>{let a=1;if(k>n||k<0)return 0;for(let i=1;i<=k;i++)a=a*(n+1-i)/i;return a;};
  function missingBits(n,k,rank) {
    if(!n||!k)return 0;
    const p=choose(n-1,k);
    return p<=rank?2**(n-1)+missingBits(n-1,k-1,rank-p):missingBits(n-1,k,rank);
  }
  function gamma(s) {
    let depth=0;
    while(depth<48&&((s>>BigInt(depth))&1n)===0n)depth++;
    const shifted=s>>BigInt(depth+1),pivot=1n<<BigInt(depth);
    return [Number(pivot+(shifted&(pivot-1n))),shifted>>BigInt(depth)];
  }
  function check(p,target,word,missing,rank) {
    const included=Array(45).fill(false),q=1-p,positions=Array.from({length:22+p},(_,j)=>2*j+q);
    let lo=0,hi=0;
    for(let j=0;j<23-p;j++)if((word&(1<<j))!==0){
      const x=2*j+p;
      included[x]=true;
      if(x<32)lo|=1<<x;else hi|=1<<(x-32);
    }
    const l=Math.floor((23+p)/2),r=Math.floor((22+p)/2),deg=Array(r).fill(0);
    const edges=Array.from({length:l},()=>[]);
    for(let u=0;u<l;u++)for(let v=0;v<r;v++){
      const x=4*u+q,y=4*v+2+q,a=Math.min(x,y),b=Math.max(x,y),d=(b-a)/2;
      if(!included[a+d])continue;
      const witness=d<=a&&included[a-d]?32*(a-d)+d:b+d<45&&included[b+d]?32*a+d:null;
      if(witness!==null){edges[u].push([v,witness]);deg[v]++;}
    }
    const taken=new Set(),code=[];
    for(let u=0;u<l;u++){
      if((missing&(1<<u))!==0){code.push([2*edges[u].length,4096+4*u+q]);continue;}
      const live=edges[u].filter(([v])=>!taken.has(v));
      if(live.length===0)throw Error("empty matching choice");
      const [v,id]=live[rank%live.length];rank=Math.floor(rank/live.length);
      taken.add(v);code.push([edges[u].length+deg[v],id]);
    }
    for(let v=0;v<r;v++)if(!taken.has(v))code.push([2*deg[v],4096+4*v+2+q]);
    code.sort((a,b)=>b[0]-a[0]);
    const groups=code.map(([,id])=>{
      if(id>=4096){if(id-4096>=45)throw Error("bad singleton");return[id-4096];}
      const a=Math.floor(id/32),d=id%32;
      const sites=[a,a+d,a+2*d,a+3*d];
      const g=sites.filter(x=>!included[x]);
      if(d<=0||sites[3]>=45||g.length!==2)throw Error("bad matching AP");
      return g;
    });
    const flat=groups.flat().sort((a,b)=>a-b);
    if(flat.length!==positions.length||flat.some((v,i)=>v!==positions[i]))throw Error("bad partition");
    totals.profiles++;totals.valid_groups+=groups.length;
    function traverse(i,k,low,high) {
      totals.visits++;
      if(!k){
        const w=(low>>>0)+(high>>>0)*2**32;
        if(!accepted.has(w))throw Error(`uncovered board ${w} from profile ${word}`);
        totals.leaves++;tracedLeaves.add(w);return;
      }
      if(groups.length-i<k)return;
      if(groups.length-i>k)traverse(i+1,k,low,high);
      for(const j of groups[i]) {
        const nl=j<32?(low|(1<<j)):low,nh=j<32?high:(high|(1<<(j-32)));
        let clean=true;
        for(const [a,b] of progressions[j])if((nl&a)===a&&(nh&b)===b){clean=false;break;}
        if(clean)traverse(i+1,k-1,nl,nh);
      }
    }
    traverse(0,target,lo,hi);
  }
  let family=null,p=0,target=0;
  for(const line of source.split("\n")) {
    const group=line.match(/^private def (even|odd)(12|13|14)Group\d+ : List \(Checked (\d+) (\d+)\)/);
    if(group){family=group[1]+group[2];p=Number(group[3]);target=Number(group[4]);continue;}
    const block=line.match(/^\s*checkedBlock (\d+) (\d+) (0x[0-9a-f]+)/);
    if(!block||family!==onlyFamily)continue;
    let prior=Number(block[2]),s=BigInt(block[3]);
    const l=Math.floor((23+p)/2),r=Math.floor((22+p)/2);
    for(let j=0;j<Number(block[1]);j++){
      let delta,extra,encoded;
      [delta,s]=gamma(s);prior+=delta;[extra,s]=gamma(s);
      const missingCount=extra-1+l-r,count=choose(l,missingCount);
      const width=count<=1?0:Math.ceil(Math.log2(count)),rank=Number(s&((1n<<BigInt(width))-1n));
      if(rank>=count)throw Error("bad subset rank");
      s>>=BigInt(width);[encoded,s]=gamma(s);
      check(p,target,prior-1,missingBits(l,missingCount,rank),encoded-1);
    }
    if(s!==0n)throw Error("unconsumed matching block");
  }
  return {family:onlyFamily,totals,terminal,unique:Array.from(tracedLeaves).sort((a,b)=>a-b)};
}

function checkPhysicalCertificates(source,readBoardIndex) {
  const capacities=JSON.parse(source.match(/abbrev capacities : List Nat := (\[[0-9, ]+\])/)[1]);
  const bank=new Set([...source.match(/def bank : List \(Nat × Nat\) := \[([^\n]+)\]/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>m[1]+","+m[2]));
  const denoms=JSON.parse(source.match(/private def denominators : List Nat := (\[[0-9, ]+\])/)[1]);
  function readTree(name) {
    const init=source.match(new RegExp(`private def ${name} : Prefix := \\(readPrefix (\\d+) (\\d+) (0x[0-9a-f]+)\\)\\.1`));
    const width=BigInt(init[1]);let stream=BigInt(init[3]);
    function walk(depth){
      if(depth===0||(stream&1n)===1n) {
        const value=Number((stream>>1n)&((1n<<width)-1n));
        stream>>=width+1n;
        return value;
      }
      stream>>=1n;
      return [walk(depth-1),walk(depth-1)];
    }
    const tree=walk(Number(init[2]));
    if(stream!==0n)throw Error("unconsumed Huffman tree "+name);
    return tree;
  }
  const geometry=readTree("geometry"),weights=readTree("weights");
  const counts={boards:0,splits:0,duals:0,windows:0,max_windows_one_board:0,min_scaled_margin:null,unused_suffix:{}};
  readBoardIndex(source,(word,bits)=>{
    const yes=Array(90).fill(false),no=Array(90).fill(false);
    let population=0;
    for(let i=0;i<45;i++){
      yes[i]=(Math.floor(word/2**i)%2)===1;
      no[i]=!yes[i];
      if(yes[i])population++;
    }
    if(population!==23)throw Error(`wrong half-population ${population}`);
    let totalWindows=0;
    function symbol(tree){
      let node=tree;
      while(Array.isArray(node)){
        node=node[Number(bits&1n)];
        bits>>=1n;
      }
      return node;
    }
    function visit(depth){
      if(depth===0)throw Error("certificate recursion exhausted");
      if((bits&1n)===1n){
        const i=45+Number((bits>>1n)&63n);bits>>=7n;
        if(i>=90||yes[i]||no[i])throw Error("redundant or invalid split "+i);
        counts.splits++;
        yes[i]=true;visit(depth-1);yes[i]=false;
        no[i]=true;visit(depth-1);no[i]=false;
        return;
      }
      const d=denoms[Number((bits>>1n)&15n)],size=Number((bits>>5n)&127n);
      if(!d)throw Error("denominator lookup failed");
      bits>>=12n;
      const coeff=Array(90).fill(0);
      let cost=0;
      for(let j=0;j<size;j++){
        const g=symbol(geometry),v=d===1?1:symbol(weights);
        const a=g%90,step=Math.floor(g/90)%29+1,k=Math.floor(g/2610)+1,cap=capacities[k],w=v===0?d:v;
        if(!bank.has(k+","+cap)||a+(k-1)*step>=90)throw Error("invalid affine window");
        for(let site=0;site<k;site++)coeff[a+step*site]+=w;
        cost+=w*cap;
      }
      let lower=cost,upper=41*d;
      for(let i=0;i<90;i++){
        if(!no[i])lower+=Math.max(0,d-coeff[i]);
        if(yes[i])upper+=Math.max(0,coeff[i]-d);
      }
      if(!(lower<upper))throw Error(`failed affine bound ${word}: ${lower} >= ${upper}`);
      const margin=upper-lower;
      counts.min_scaled_margin=counts.min_scaled_margin===null?margin:Math.min(counts.min_scaled_margin,margin);
      counts.duals++;counts.windows+=size;totalWindows+=size;
    }
    visit(8);
    if (bits !== 1n) throw Error('expected the one-bit framing suffix');
    counts.unused_suffix['1'] = (counts.unused_suffix['1'] || 0) + 1;
    counts.boards++;
    counts.max_windows_one_board=Math.max(counts.max_windows_one_board,totalWindows);
  });
  return counts;
}

function replay(source) {
  const profiles = verifyProfiles(source);
  const matchingByFamily = {};
  const seen = new Set();
  const totals = {};
  for (const profile of profiles) {
    const result = checkMatchingPrograms(source, profile.family, readBoardIndex);
    if (result.totals.profiles !== profile.mask_count) throw new Error("profile count differs");
    for (const word of result.unique) {
      if (seen.has(word)) throw new Error("overlapping parity routes");
      seen.add(word);
    }
    const statistics = {...result.totals, unique_leaves: result.unique.length};
    matchingByFamily[profile.family] = statistics;
    for (const [key, value] of Object.entries(statistics)) totals[key] = (totals[key] || 0) + value;
  }
  const {accepted, terminal} = readBoardIndex(source);
  if (accepted.size !== seen.size || [...accepted].some(word => !seen.has(word))) {
    throw new Error("the reachable boards and the partitioned catalogue differ");
  }
  return {
    source_blob: "07c5935e169cca5dbe994d8e5c85572ad06a3275",
    source_sha256: "bb2e5ac17462f14dc896a1132c63865d6ada9cc4bd210afbe15d33ea0721ce8a",
    classification: "Independent exhaustive arithmetic replay. The full stock Lean run is separate.",
    profiles,
    matching_by_family: matchingByFamily,
    matching_total: totals,
    complete_catalogue: terminal,
    physical: checkPhysicalCertificates(source, readBoardIndex)
  };
}

const raw = fs.readFileSync(process.argv[2]);
const hash = crypto.createHash('sha256').update(raw).digest('hex');
if (hash !== 'bb2e5ac17462f14dc896a1132c63865d6ada9cc4bd210afbe15d33ea0721ce8a') {
  throw new Error('input must be the rank-23 proof with the archived SHA-256');
}
console.log(JSON.stringify(replay(raw.toString('utf8')), null, 2));
