import fs from 'node:fs';
import assert from 'node:assert/strict';
const source=new URL('weighted-transducer.json',import.meta.url);
const cert=JSON.parse(fs.readFileSync(source,'utf8'));
function closure(){const n=64;const tr=[0,1].map(a=>Array.from({length:64},(_,s)=>{let y=0n;for(let e=0;e<=1;e++)y|=1n<<BigInt((((s<<1)|a)^(s|((s>>1)|(e<<5))))&63);return y}));const mask=0x5555555555555555n,full=(1n<<64n)-1n,start=Array.from({length:9},()=>1).reduce((s,a)=>step(s,a),full);const idx=new Map([[start,0]]),sets=[start],edge=[];function step(s,a){let out=0n;for(let j=0;j<64;j++)if((s>>BigInt(j))&1n)out|=tr[a][j];return out}for(let i=0;i<sets.length;i++){let s=sets[i],row=[];for(let a=0;a<=1;a++){if(!a&&(s&mask)!==0n&&(s&(full^mask))!==0n){row.push(-1);continue}let v=step(s,a);if(!idx.has(v)){idx.set(v,sets.length);sets.push(v)}row.push(idx.get(v))}edge.push(row);if(sets.length>50000)throw Error('large')}let rtn=new Set(sets.map((s,i)=>[s,i]).filter(([s,i])=>(s&~start)===0n).map(x=>x[1]));let good=new Set(rtn),prev=0;while(prev!==good.size){prev=good.size;edge.forEach((rr,i)=>{if(rr.some(j=>good.has(j)))good.add(i)})}return {edge,sets:sets.map(s=>s.toString(16)),rtn:[...rtn],good:[...good]}}
function minimize(g,emit){let n=g.sets.length,T=[...g.edge.map(e=>e.map(j=>j<0?n:j)),[n,n]],c=Array(n).fill(0).concat(1),rd=0;let out=g.sets.map((s,i)=>{let z=BigInt('0x'+s),mask=0x5555555555555555n;return g.edge[i][0]<0?'?':z&mask?'0':'1'}).concat('D');for(;;){let map=new Map,nx=T.map((e,i)=>{let k=[i!==n,emit?out[i]:'',...e.map(j=>c[j])].join(',');if(!map.has(k))map.set(k,map.size);return map.get(k)});rd++;if(nx.every((x,i)=>x===c[i]))break;c=nx}let N=Math.max(...c)+1,tt=Array(N),sets=Array(N).fill(0n),colors=Array(N);T.forEach((e,i)=>{tt[c[i]]=e.map(j=>c[j]);if(i<n)sets[c[i]]|=BigInt('0x'+g.sets[i]);colors[c[i]]=out[i]});return {edges:tt,masks:sets.map(s=>'0x'+s.toString(16)),colors,round:rd,initial:c[0],dead:c[n]}}
const m=minimize(closure(),true);
assert.equal(m.dead,120);assert.equal(m.initial,0);
const cap=526;
let w=m.edges.map((v,s)=>s===m.dead?0:cap);
for(;;){const x=m.edges.map(([a,b],s)=>Math.min(w[s],Math.floor(2*(w[a]+w[b])/3)));if(x.every((v,i)=>v===w[i]))break;w=x;}
m.weights=w;
assert.deepEqual(m.edges.map((e,i)=>[m.masks[i],...e,w[i]]),cert.rows);
function audit(c,depth=18){
 const S=64,F=(1n<<64n)-1n;
 const bit=(s,j)=>(s>>j)&1;
 const table=Array.from({length:64},(_,s)=>[0,1].map(a=>[0,1].map(e=>{
  const next=(j)=>j===0?a:j===7?e:bit(s,j-1);let v=0;for(let j=1;j<=6;j++)v|=(next(j-1)^(next(j)|next(j+1)))<<(j-1);return v})));
 function step(set,a){let z=0n;for(let i=0;i<S;i++)if(set>>BigInt(i)&1n)for(let v of table[i][a])z|=1n<<BigInt(v);return z}
 function allowed(s,a){if(a)return true;let k;for(let i=0;i<S;i++){if(!(s>>BigInt(i)&1n))continue;if(k===undefined)k=i&1;else if(k!==(i&1))return false}return true}
 const states=c.masks.map(BigInt),weights=c.weights;
 let reset=F;for(let i=0;i<9;i++)reset=step(reset,1);
 if((reset&~states[0])!==0n||c.dead!==120||c.edges.length!==121||4*weights[0]<526)throw Error('initial');
 let edges=0,reject=0;
 for(let i=0;i<120;i++){const [z,o]=c.edges[i];if(weights[i]<1||weights[i]>526||3*weights[i]>2*(weights[z]+weights[o]))throw Error('weight');for(let a=0;a<2;a++){const j=c.edges[i][a];if(j===120){reject++;continue}if(!allowed(states[i],a)||(step(states[i],a)&~states[j])!==0n)throw Error('edge '+i);edges++}}
 const indexed=new Map([[reset.toString(),0]]),sets=[reset],quot=[0],arc=[];
 for(let i=0;i<sets.length;i++){const s=sets[i],j=quot[i],out=[];for(let a=0;a<2;a++){let k=c.edges[j][a];if(allowed(s,a)!==(k!==120))throw Error('invalid language');if(k===120){out.push(-1);continue}let t=step(s,a),key=t.toString();if((t&~states[k])!==0n)throw Error('image containment');if(indexed.has(key)){const z=indexed.get(key);if(quot[z]!==k)throw Error('inconsistent quotient')}else{indexed.set(key,sets.length);sets.push(t);quot.push(k)}out.push(indexed.get(key))}arc.push(out)}
 let counts=Array.from({length:121},(_,i)=>i===120?0n:1n);const values=[];for(let i=0;i<=150;i++){const y=counts[0];values.push(y.toString());if(3n**BigInt(i)>4n*2n**BigInt(i)*y)throw Error('count');counts=c.edges.map(([l,r])=>counts[l]+counts[r])}
 const accepted=Array(depth+1).fill(0),tested=Array(depth+1).fill(0);function walk(q,i,j){tested[j]++;if((q>=0)!==(i!==120))throw Error('short word');if(q>=0)accepted[j]++;if(j===depth)return;for(let a=0;a<2;a++)walk(q<0?-1:arc[q][a],c.edges[i][a],j+1)}walk(0,0,0);
 for(let i=0;i<=depth;i++)if(accepted[i].toString()!==values[i])throw Error('direct finite count');
 return {width:6,strip_transition_triples:256,accepted_edges:edges,rejected_edges:reject,reachable_strip_sets:sets.length,productive_states:(new Set(quot)).size,rejection_states:1,initial_weight:weights[0],maximum_weight:Math.max(...weights),minimum_live_weight:Math.min(...weights.slice(0,120)),reset_image:'0x'+reset.toString(16),direct_words:tested.reduce((x,y)=>x+y,0),checked_through:depth,accepted,counts_at:{25:values[25],50:values[50],75:values[75],100:values[100],150:values[150]},analytic_inequality:'4*2^n*count(n) >= 3^n',scope:'Nine initial black cells followed by an accepted word; temporal periodicity reading those bits is impossible on a left-finite initial line if the bridge checks.'};
}
process.stdout.write(JSON.stringify(audit(m),null,2)+'\n');
