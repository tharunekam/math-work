const fs = require("node:fs");
const path = require("node:path");
const {exactE142Continuation, splitSubsets} = require("../candidate-geometry.cjs");

function emitRankPairs(fronts,tails,consume) {
 const n=tails.length,words=Math.ceil(n/32),columns=Array.from({length:23},()=>new Uint32Array(words));
 for(let i=0;i<n;i++){let x=tails[i];while(x){const b=x&-x;columns[31-Math.clz32(b)][i>>>5]|=1<<(i&31);x^=b;}}
 const full=(1n<<BigInt(n))-1n,packed=columns.map(w=>{let digits="";for(let i=w.length-1;i>=0;i--)digits+=w[i].toString(16).padStart(8,"0");return BigInt("0x"+digits);}),classes=new Map();
 for(let d=1;3*d<45;d++)for(let a=0;a<22&&a+3*d<45;a++){if(a+3*d<22)continue;let low=0,target=full,nHigh=0;for(let t=0;t<4;t++){const j=a+t*d;if(j<22)low|=1<<j;else {target&=packed[j-22];nHigh++;}}if(!target)continue;const r=classes.get(low)||{low,drop:0n,nHigh};r.drop|=target;r.nHigh=Math.min(r.nHigh,nHigh);classes.set(low,r);}
 const rows=Array.from(classes.values(),r=>({low:r.low,keep:full^r.drop,n:r.nHigh})).sort((a,b)=>a.n-b.n);
 let survivors=0,filters=0,viable=0;for(const f of fronts){let live=full;for(const r of rows)if((f&r.low)===r.low){live&=r.keep;filters++;if(!live)break;}if(!live)continue;viable++;
 const hex=live.toString(16);for(let end=hex.length,index=0;end>0;end-=8,index+=32){let mask=parseInt(hex.slice(Math.max(0,end-8),end),16)|0;while(mask){const bit=mask&-mask,id=index+31-Math.clz32(bit);if(id>=n)throw Error("suffix ID outside pool");consume(f+tails[id]*2**22);survivors++;mask^=bit;}}}
 return{physical_prefixes:fronts.length,physical_suffixes:tails.length,possible_pairs:fronts.length*tails.length,applied_filters:filters,viable_prefixes:viable,survivors};
}

function physical45(word){const lo=word|0,hi=Math.floor(word/2**32);function shifted(d){return d<32?((lo>>>d)|(hi<<(32-d))):hi>>>(d-32);}for(let d=1;3*d<45;d++){if((lo&shifted(d)&shifted(2*d)&shifted(3*d))||(d<=4&&(hi&(hi>>>d)&(hi>>>(2*d))&(hi>>>(3*d)))))return false;}return true;}

const [rank, shard, parts] = process.argv.slice(2).map(Number);
if (![rank, shard, parts].every(Number.isInteger) || rank < 8 || rank > 14 || parts < 1 || shard < 0 || shard >= parts) throw Error("pass suffix rank 8..14, shard index, shard count");
const sourcePath = path.join(__dirname, "../../20261208-w382-width-mask/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H1.lean");
const source = fs.readFileSync(sourcePath, "utf8");
const check = exactE142Continuation(source, 19);
const lowRank = 21-rank;
const f = splitSubsets(22,lowRank,lowRank)[lowRank].filter(w => w%parts === shard);
const t = splitSubsets(23,rank,rank)[rank];
const result = {suffix_rank: rank, shard, parts, right_states: 0, max_right_states: 0, max_depth: 0, root_closures: 0, six_bit_prefixes: Array(64).fill(0)};
const joined = emitRankPairs(f,t,w => {
  if (!physical45(w)) throw Error("progression in a surviving left half");
  const v = check(w);
  if (!v.ok) throw Error("candidate returned false at "+w);
  result.right_states += v.states;
  result.root_closures += Number(v.states===1);
  result.max_depth = Math.max(result.max_depth,v.depth);
  if(v.states>result.max_right_states){result.max_right_states=v.states;result.heaviest_word=w;}
  result.six_bit_prefixes[w%64]++;
});
console.log(JSON.stringify({...result,...joined},null,2));
