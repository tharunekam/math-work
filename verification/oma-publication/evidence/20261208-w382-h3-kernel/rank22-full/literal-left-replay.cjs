const fs = require("node:fs");
const path = require("node:path");
const {fastEnumerateHalf} = require("../rank22-cores/enumerate-free-halves.cjs");

function splitSubsets(n,lo,hi){const groups=Array.from({length:hi+1},()=>[]);function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}const cap=1<<n;for(let w=0;w<cap;w++){const k=pop(w);if(k<lo||k>hi)continue;let free=true;for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}if(free)groups[k].push(w);}return groups;}

function crossFilterWitness(k,fronts,tails,words) {
 function pack(n){let hex="";for(let i=n.length-1;i>=0;i--)hex+=n[i].toString(16).padStart(8,"0");return BigInt("0x"+(hex||"0"));}
 const width=22,N=tails.length,chunks=Math.ceil(N/32),raw=Array.from({length:23},()=>new Uint32Array(chunks));
 const ids=new Map();for(let i=0;i<N;i++){const w=tails[i];ids.set(w,i);let bits=w;while(bits){const q=bits&-bits,j=31-Math.clz32(q);raw[j][i>>>5]|=1<<(i&31);bits^=q;}}
 const all=(1n<<BigInt(N))-1n,cols=raw.map(pack),by=new Map();let geometries=0;for(let d=1;3*d<45;d++)for(let a=0;a<22&&a+3*d<45;a++){if(a+3*d<22)continue;geometries++;let lo=0,hi=0,bits=all,nwin=0;for(let t=0;t<4;t++){const j=a+t*d;if(j<22)lo|=1<<j;else{hi|=1<<(j-22);bits&=cols[j-22];nwin++;}}if(bits===0n)continue;
 const key=lo;let row=by.get(key);if(!row){row={lo,drop:0n,n:nwin};by.set(key,row);}row.drop|=bits;row.n=Math.min(row.n,nwin);}
 const rows=Array.from(by.values(),z=>({lo:z.lo,keep:all^z.drop,n:z.n})).sort((a,b)=>a.n-b.n);
 const expected=new Map();for(const word of words){const hi=Math.floor(word/2**width),id=ids.get(hi);if(id===undefined)continue;const lo=word%(2**width);let list=expected.get(lo);if(!list){list=[];expected.set(lo,list);}list.push(id);}
 let viable=0,count=0,triggered=0,equal=0;for(const f of fronts){let live=all;for(const r of rows){if((f&r.lo)===r.lo){live&=r.keep;triggered++;if(live===0n)break;}}let actual=0n;const list=expected.get(f);if(list){for(const id of list)actual|=1n<<BigInt(id);expected.delete(f);count+=list.length;}if(actual!==live)throw Error("packed 22/23 join failure in rank "+k+" at prefix "+f);equal++;if(live)viable++;}
 if(expected.size)throw Error("orphan physical prefix");return{suffix_rank:k,physical_prefixes:fronts.length,physical_suffixes:tails.length,possible_pairs:fronts.length*tails.length,cross_progressions:geometries,nonempty_trigger_families:rows.length,applied_bitmap_filters:triggered,prefixes_compared:equal,prefixes_with_survivors:viable,matched_boards:count};
}

const caps = JSON.parse(fs.readFileSync(path.join(__dirname, "../integral-cover/interval-capacities-through-45.json"), "utf8")).rows.map(row => row.cap);
const physical = [];
fastEnumerateHalf(45, 22, caps, word => physical.push(word));
const fronts = splitSubsets(22, 8, 13), tails = splitSubsets(23, 9, 14);
const result = [];
for (let rank = 14; rank >= 9; rank--) result.push(crossFilterWitness(rank, fronts[22-rank], tails[rank], physical));
console.log(JSON.stringify(result, null, 2));
