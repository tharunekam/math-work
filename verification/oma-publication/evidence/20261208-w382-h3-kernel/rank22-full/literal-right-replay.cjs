const fs = require("node:fs");
const path = require("node:path");
const {fastEnumerateHalf} = require("../rank22-cores/enumerate-free-halves.cjs");

function exactE142H2Continuation(source){
 const pageLine=source.split("\n").find(s=>s.startsWith("private def page (i : Nat)"));
 const pages=Array.from(pageLine.matchAll(/0x[0-9a-f]+/g),m=>BigInt(m[0]));if(pages.length!==32)throw Error("missing 12-site pages");
 const tile=new Uint8Array(4096),independent=new Uint8Array(4096);let mismatches=0;
 for(let w=0;w<4096;w++){tile[w]=Number((pages[w>>>7]>>BigInt(12*(w&127)))&15n);
   let val=0;for(let d=1;3*d<12;d++){const ap=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(ap){const b=ap&-ap;val=Math.max(independent[w^b],independent[w^(b<<d)],independent[w^(b<<(2*d))],independent[w^(b<<(3*d))]);break;}}
   independent[w]=w?(val||independent[w&(w-1)]+1):0;if(independent[w]!==tile[w])mismatches++;
 }
 if(mismatches)throw Error("literal twelve-site capacity mismatch: "+mismatches);
 const line=source.match(/def layouts : List \(List Nat\) :=\n  (\[[^\n]+\])/);const layouts=JSON.parse(line[1]);if(!layouts.every(parts=>parts.reduce((a,b)=>a+b,0)===23))throw Error("bad partition");
 const table=new Uint8Array(1<<23),full22=(1<<22)-1,full23=(1<<23)-1;
 function cap(n){if(table[n])return table[n]-1;let b=n<1<<22?13:14;for(const parts of layouts){let sum=0,rest=n;
   for(const k of parts){sum+=tile[rest&((1<<k)-1)];rest>>>=k;}if(sum<b)b=sum;
 }table[n]=b+1;return b;}
 function compressEven(v){v&=0x55555555;v=(v|(v>>>1))&0x33333333;v=(v|(v>>>2))&0x0f0f0f0f;v=(v|(v>>>4))&0x00ff00ff;return(v|(v>>>8))&65535;}
 function packs(a,b){if(cap(a&full22)+cap(((a>>>22)|(b<<10))&full23)<=18)return true;
 if(cap(a&full23)+cap(((a>>>23)|(b<<9))&full22)<=18)return true;
 return cap(compressEven(a)|(compressEven(b)<<16))+cap(compressEven(a>>>1)|(compressEven(b>>>1)<<16))<=18;}
 const blocked=Array.from({length:22},(_,j)=>{const i=j+45,res=[];for(let d=i-44;3*d<=i;d++){let l=0,h=0;for(let t=1;t<=3;t++){const k=i-t*d;if(k<32)l|=1<<k;else h|=1<<(k-32);}res.push([l,h]);}return res;});
 const rules=Array.from({length:90},(_,i)=>{let a=[];for(let d=1;2*d<=i&&i+d<90;d++){const j=i+d-45;a.push([i-d,i-2*d,j<32?~(1<<j):-1,j>=32?~(1<<(j-32)):-1]);}return a;});
 const active=new Uint8Array(90);
 return function judge(word){const left=word|0,high=Math.floor(word/2**32);for(let i=0;i<32;i++)active[i]=(left>>>i)&1;for(let i=32;i<45;i++)active[i]=(high>>>(i-32))&1;
 let lo=-1;for(let j=0;j<22;j++)for(const [a,b] of blocked[j])if((left&a)===a&&(high&b)===b){lo&=~(1<<j);break;}
 let states=0,depth=0;function visit(fuel,a,b,A,B){states++;depth=Math.max(depth,45-fuel);if(packs(a,b))return true;if(!fuel)return false;
 const low=a&~A,hi=b&~B;if(!(low||hi))return false;const j=low?31-Math.clz32(low&-low):63-Math.clz32(hi&-hi);
 const x=j<32?1<<j:0,y=j<32?0:1<<(j-32);if(!visit(fuel-1,a&~x,b&~y,A,B))return false;
 const i=j+45;let aa=a,bb=b;for(const [p,q,ml,mh] of rules[i])if(active[p]&&active[q]){aa&=ml;bb&=mh;}active[i]=1;const ok=visit(fuel-1,aa,bb,A|x,B|y);active[i]=0;return ok;
 }const ok=visit(45,lo,8191,0,0);return{ok,states,depth};};
}

const ROOT = __dirname;
const [name] = fs.readdirSync(path.join(ROOT, "proofs"));
const source = fs.readFileSync(path.join(ROOT, "proofs", name), "utf8");
const caps = JSON.parse(fs.readFileSync(path.join(ROOT, "../integral-cover/interval-capacities-through-45.json"), "utf8")).rows.map(row => row.cap);
const check = exactE142H2Continuation(source);
if (check(0).ok) throw Error("negative control accepted");
const results = new Map();
fastEnumerateHalf(45, 22, caps, word => {
  const suffix = Math.floor(word / 2**22);
  const rank = suffix.toString(2).replace(/0/g, "").length;
  const row = results.get(rank) || {boards: 0, states: 0, max_depth: 0, max_states: 0, root_closures: 0};
  const proof = check(word);
  if (!proof.ok) throw Error("false continuation at " + word);
  row.boards++; row.states += proof.states; row.root_closures += Number(proof.states === 1);
  row.max_depth = Math.max(row.max_depth, proof.depth);
  if (proof.states > row.max_states) { row.heaviest_word = word; row.max_states = proof.states; }
  results.set(rank, row);
});
console.log(JSON.stringify(Object.fromEntries(results), null, 2));
