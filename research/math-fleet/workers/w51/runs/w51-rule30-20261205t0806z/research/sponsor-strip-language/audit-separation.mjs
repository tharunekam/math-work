import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function scalarStripImage(width, states, boundary) {
  const next = new Set();
  for (const state of states) {
    for (const outside of [0, 1]) {
      let value = 0;
      for (let index = 0; index < width; index++) {
        const west = index === 0 ? boundary : (state >> (index - 1)) & 1;
        const center = (state >> index) & 1;
        const east = index + 1 === width ? outside : (state >> (index + 1)) & 1;
        value |= (west ^ (center | east)) << index;
      }
      next.add(value);
    }
  }
  return next;
}

function findBridge(nodes, rows) {
 const full=(1n<<35n)-1n;
 function step5(mask,b){let next=0n;for(let q=0;q<35;q++)if((mask>>BigInt(q))&1n){let p=rows[b][q];if(p<35)next|=1n<<BigInt(p)}return next}
 const key=(a,b)=>a+"/"+b, queue=[[0,full,""]],seen=new Set([key(0,full)]),layer={};
 for(let n=0;n<queue.length;n++){const [s,m,w]=queue[n];layer[w.length]=(layer[w.length]||0)+1;if(s===0&&m===0n)return {word:w,len:w.length,covered:n+1,layer};
 for(let b=0;b<2;b++){const t=nodes[s][b];if(t===120)continue;const p=step5(m,b),k=key(t,p);if(!seen.has(k)){queue.push([t,p,w+String(b)]);seen.add(k)}}}
 return {covered:queue.length,noBridge:true};
}

function auditStrictSeparation(fiveSource,sixSource,scalarStripImage,findBridge){
 const assert=(b,m)=>{if(!b)throw Error(m)},table=name=>{const m=fiveSource.match(new RegExp(`^def ${name} : List Nat := \\[([^\\]]+)\\]`,"m"));assert(m,"missing "+name);return m[1].split(",").map(x=>x.trim())};
 const five=[table("minDfa35Next0").map(Number),table("minDfa35Next1").map(Number)];
 const physical5=table("reach80Sets").map(BigInt);assert(physical5.length===80,"80 physical five states");
 const matches=[...sixSource.matchAll(/⟨(0x[0-9a-f]+), (\d+), (\d+), \d+⟩/g)],six=matches.map(m=>[+m[2],+m[3]]),masks=matches.map(m=>BigInt(m[1]));
 assert(matches.length===121&&five.every(r=>r.length===35),"observer table sizes");
 const initial=n=>new Set(Array.from({length:2**n},(_,i)=>i)),toSet=(m,n)=>new Set([...initial(n)].filter(i=>(m>>BigInt(i)&1n)===1n)),
 mask=st=>[...st].reduce((m,i)=>m|1n<<BigInt(i),0n),hex=q=>"0x"+q.toString(16);
 const loop="000000000101001",barrier="010100";
 const fold5=(q,w)=>{for(const b of w)q=five[+b][q]??35;return q};
 const all5=Array.from({length:35},(_,i)=>i);
 assert(all5.every(q=>fold5(q,barrier)===35)&&all5.every(q=>fold5(q,"111111111")===0),"five reset or uniform blocker");
 function scalar(width,states,word){for(let i=0;i<word.length;i++){let b=+word[i];if(b===0&&new Set([...states].map(s=>s&1)).size!==1)return{failure:i};states=scalarStripImage(width,states,b)}return{states}}
 const physical5fail=physical5.map(m=>scalar(5,toSet(m,5),barrier).failure);
 assert(physical5fail.every(i=>Number.isInteger(i)),"one of 80 original strip masks accepts barrier");
 let productiveArcs=0;
 for(let i=0;i<120;i++)for(let b=0;b<=1;b++){
   let t=six[i][b];if(t===120)continue;
   const run=scalar(6,toSet(masks[i],6),String(b));
   assert(run.states!==undefined && (mask(run.states)&~masks[t])===0n,"unsound productive arc "+i+"/"+b);productiveArcs++;
 }
 let initial6=scalar(6,initial(6),"111111111").states;assert(mask(initial6)===masks[0],"nine-black initial strip mask");
 let q=0, exact=initial6;const track=[{q,actual:hex(mask(exact)),cover:hex(masks[q])}];
 for(const b of loop){q=six[q][+b];let r=scalar(6,exact,b);assert(r.states&&q!==120,"physical loop failed");exact=r.states;
 assert((mask(exact)&~masks[q])===0n,"strip coverage");track.push({q,actual:hex(mask(exact)),cover:hex(masks[q])});}
 assert(q===0&&loop.slice(8,14)===barrier,"loop endpoint or promised factor");
 const bfs=findBridge(six,five);assert(bfs.word===loop&&bfs.len===15,"shortest lexical loop with universal rejection");
 const counts=[Array(121).fill(0n)];counts[0][0]=1n;const ex=[];
 for(let n=0;n<=64;n++){let total=counts[n].slice(0,120).reduce((a,b)=>a+b,0n);assert(3n**BigInt(n)<=4n*(2n**BigInt(n))*total,"count");
 if([0,1,4,8,16,32,64].includes(n))ex.push({suffix_length:n,marked_length:n+24,distinct_live_suffixes:String(total)});
 const z=Array(121).fill(0n);for(let i=0;i<120;i++)for(const t of six[i])if(t!==120)z[t]+=counts[n][i];counts.push(z)}
 return{schema:1,source_sponsor:"WolframInstitute/Rule30PrizeKit@86e18fa1a764f0b208cb6de174422dfcc345dfdd",original_width_five_credit:"Katip Kurtuluş and contributors, Rule30LongRunTails, PRs 437 and 456",factor:barrier,observer_loop:loop,original_five_live_states_blocked:35,original_five_states_reset_by_nine_ones:35,original_five_physical_sets_blocked:80,physical_five_failure_tick_histogram:physical5fail.reduce((a,i)=>(a[i]=(a[i]||0)+1,a),{}),six_physical_productive_arcs_verified:productiveArcs,six_cover_trace:track,shortest_loop_product_search:bfs,six_counts:ex,scope:"Every accepted six-cell suffix can follow the verified observer loop. Every valid five-cell block starts with at least nine black symbols and then follows a live tail, hence their concatenations have a live five-cell run. A factor that kills every live state cannot occur, including across block boundaries. These results concern this particular registered sponsor language. Current Lean source and full unrestricted singleton statement require separate kernel evidence."}
}

const [fivePath,sixPath] = process.argv.slice(2);
if (!fivePath || !sixPath) throw Error("Supply the original Rule30LongRunTails.lean and W51StripAutomaton.lean paths");
function pinned(path,digest){const bytes=readFileSync(path);if(createHash("sha256").update(bytes).digest("hex")!==digest)throw Error("Source mismatch: "+path); return bytes.toString("utf8");}
const five=pinned(fivePath,"5f753a65c66501999a4c9f2c330a593aa135735b9fd022462ea99d4fc5ccad2c");
const six=pinned(sixPath,"c9c1a8725e84ae07ee6ce6bb6f81b963adfc304d5b1ec3a0c71df6973110171c");
console.log(JSON.stringify(auditStrictSeparation(five,six,scalarStripImage,findBridge),null,2));
