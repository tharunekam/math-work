function validate(s){const queries=s.selected.map(r=>r.X).sort((a,b)=>a-b);const max=queries.at(-1);
const base=new Uint8Array(Math.floor(Math.sqrt(max))+1),P=[];for(let p=3;p<base.length;p+=2)if(!base[p]){P.push(p);for(let n=p*p;n<base.length;n+=2*p)base[n]=1;}
const block=524288,words=new Uint32Array(block/32),rank={},pop=n=>{n-=(n>>>1)&0x55555555;n=(n&0x33333333)+((n>>>2)&0x33333333);return ((n+(n>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};let count=1,qi=0;
for(let start=3;start<=max;start+=2*block){
 const len=Math.min(block,Math.floor((max-start)/2)+1),end=start+2*(len-1);words.fill(0);
 for(const p of P){if(p*p>end)break;let n=Math.max(p*p,Math.ceil(start/p)*p);if(!(n&1))n+=p;for(let j=(n-start)/2;j<len;j+=p)words[j>>>5]|=1<<(j&31);}
 let next=0;while(qi<queries.length&&queries[qi]<=end+1){
  const q=queries[qi++],stop=Math.floor((q-start)/2)+1;while(next<stop&&next%32){count+=1-((words[next>>>5]>>>(next&31))&1);next++}
  while(next+32<=stop){count+=32-pop(words[next>>>5]);next+=32}
  while(next<stop){count+=1-((words[next>>>5]>>>(next&31))&1);next++}rank[q]=count;
 }
 while(next<len&&next%32){count+=1-((words[next>>>5]>>>(next&31))&1);next++}while(next+32<=len){count+=32-pop(words[next>>>5]);next+=32}while(next<len){count+=1-((words[next>>>5]>>>(next&31))&1);next++}
}
if(qi!==queries.length)throw Error("unread rank");let first=0,extensionCount=0;const m=new Map(s.selected.map(v=>[v.tag,v]));
for(const r of s.selected)if(rank[r.X]!==r.M)throw Error("physical rank mismatch "+r.tag);
for(const b of s.used){const src=m.get(b.source);let x=src.X,cap=rank[x];for(const a of b.layers){if(a.x!==x||a.y!==2*x||2n**BigInt(a.e)>BigInt(x)+1n||BigInt(a.e)*BigInt(a.end_rank_bound+1)<=BigInt(a.e)*BigInt(cap)+BigInt(a.y))throw Error("invalid extension "+a.x);x=a.y;cap=a.end_rank_bound;extensionCount++;}
 if(first!==b.first||b.X!==x||cap!==b.M||15*cap>first+1036012||first>x)throw Error("uncovered "+first);first=x+1;}
if(first<=2147483648)throw Error("base incomplete");
return {method:"Independent Eratosthenes bitset with 32-bit population counts; exact integer replay of every original block cap, dyadic budget, and adjoining closed base interval",selected_count:s.selected.length,physically_counted_odds:Math.floor((max-1)/2),maximum:max,base_intervals:s.used.length,additional_budgets:extensionCount,base_certified_through:first-1,rank};}

const fs = require('fs');
const certificate = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const replay = validate(certificate);
if (JSON.stringify(replay) !== JSON.stringify(certificate.independent)) throw Error('stored independent replay differs');
process.stdout.write(JSON.stringify(replay)+'\n');
