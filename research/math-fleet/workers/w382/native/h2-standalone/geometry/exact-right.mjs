/** Decide whether 19 free right sites survive all 3-left-1-right obstructions. */
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
export function rightAvail(fixed){let bad=0n;for(let d=1n;3n*d<90n;d++)bad|=(fixed<<d)&(fixed<<(2n*d))&(fixed<<(3n*d));return ((1n<<45n)-1n)^((bad>>45n)&((1n<<45n)-1n));}
function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0xf0f0f0f)*0x1010101)>>>24;}
export function scope19(){
 const a=22,b=23,size=45,nearMask=(1<<a)-1;
 const rules=[[],[],[],[]],fat=Array.from({length:24},()=>[]);
 for(let d=1;3*d<size;d++)for(let i=0;i+3*d<size;i++){
  let x=0,y=0;for(let j=0;j<4;j++){const h=i+j*d;if(h<22)x|=1<<h;else y|=1<<(h-a);}
  if(!x||!y)continue;const n=pop(x);rules[n].push([x,y]);
 }
 function free(w,n){for(let d=1;3*d<n;d++)if((w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))!==0)return false;return true;}
 for(let w=0;w<(1<<b);w++)if(free(w,b))fat[pop(w)].push(w);
 const boundary=Array.from({length:b+1},()=>[]);
 for(let k=4;k<=14;k++){const f=fat[k];const bans=new Uint32Array(f.length);for(let j=0;j<f.length;j++){const y=f[j];let forbid=0;for(const [x,z] of rules[1])if((y&z)===z)forbid|=x;bans[j]=forbid;}boundary[k]=bans;}
 const cache=new Int8Array(1<<a),minimal=[];const stats={nodes:0,tested:0,success:0,neg:0,concrete:0};
 function exists(A){
 if(cache[A])return cache[A]===1;
 stats.nodes++;const k=pop(A);
 if(k<5){cache[A]=-1;return false;}
 let choices=A;while(choices){const bit=choices&-choices;choices^=bit;if(exists(A^bit)){cache[A]=1;return true;}}
 if(!free(A,a)){cache[A]=-1;return false;}
 let ban=0;const pairs=[];
 for(const [x,y] of rules[3])if((A&x)===x)ban|=y;
 for(const [x,y] of rules[2])if((A&x)===x)pairs.push(y);
 stats.tested++;const tail=fat[19-k],banNear=boundary[19-k];
 for(let j=0;j<tail.length;j++){const B=tail[j];if((B&ban)||(A&banNear[j]))continue;let ok=true;for(const p of pairs)if((p&B)===p){ok=false;break;}if(ok){stats.success++;minimal.push([A,B]);cache[A]=1;return true;}}
 stats.neg++;cache[A]=-1;return false;
 }
 return {exists,stats,minimal,cache,levels:fat.map(a=>a.length)};
}
function main() {
 const here=new URL(".",import.meta.url);
 const blob=readFileSync(new URL("../../../census/population22.u64le",here));
 if(createHash("sha256").update(blob).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")throw Error("Catalogue SHA mismatch");
 const freq=new Map();for(let i=0;i<blob.length;i+=8){const word=blob.readBigUInt64LE(i),key=Number(rightAvail(word)&((1n<<22n)-1n));freq.set(key,(freq.get(key)??0)+1);}
 const p=scope19(),by={},excluded=[],viable=[];for(const [v,n] of [...freq.entries()].sort((a,b)=>pop(a[0])-pop(b[0]))){const k=pop(v),answer=p.exists(v);by[k]??=[0,0];by[k][answer?1:0]+=n;(answer?viable:excluded).push(v);}
 const report={width:45,cut:22,goal:19,physical_words:blob.length/8,by_live_near_count:by,
                tail_population_counts:p.levels,excluded_available_sets:excluded.length,viable_available_sets:viable.length,
                excluded_physical_words:Object.values(by).reduce((s,[n])=>s+n,0),viable_physical_words:Object.values(by).reduce((s,p)=>s+p[1],0)};
 console.log(JSON.stringify(report,null,2));
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) main();
