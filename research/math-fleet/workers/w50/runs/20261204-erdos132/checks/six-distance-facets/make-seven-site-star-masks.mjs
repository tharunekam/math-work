// Build explicit site/color maps for every seven-site survivor after all six-site deletions.
import assert from "node:assert/strict";
import {readFileSync,writeFileSync} from "node:fs";
const bank=JSON.parse(readFileSync(process.argv[2],"utf8"));
const higher=[...bank.seven.map(x=>x.word),"000112013312233201123"];
const sites=n=>Array.from({length:n},(_,i)=>i);
function permutations(S){return S.length?S.flatMap((x,i)=>permutations(S.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];}
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
function plan(n,p){let e=[];for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)e.push(edge(n,p[i],p[j]));return e;}
function norm(w,e){let m=[-1,-1,-1,-1],next=0,h=0;for(const i of e){const x=+w[i];if(m[x]===-1)m[x]=next++;h=4*h+m[x];}return h;}
function collection(n,words,withMap){
  const orders=permutations(sites(n)).map(p=>[p,plan(n,p)]),result=new Map();
  for(let i=0;i<words.length;i++)for(const [p,e] of orders){
    const k=norm(words[i],e);
    if(!result.has(k))result.set(k,withMap?[i,p]:true);
  }
  return result;
}
function grow(w,n,star){let t=[],k=0;for(let i=0;i<n;i++){for(let j=i+1;j<n;j++)t.push(+w[k++]);t.push(star%4);star=Math.floor(star/4);}return t;}
function pack(v,b){return v.reduceRight((a,x)=>(a<<BigInt(b))+BigInt(x),0n);}
function reduced(s,i){let a=4**i;return s%a+a*Math.floor(s/(4*a));}
const allowed=collection(6,bank.six,false),high=collection(7,higher,true);
const direct=plan(7,sites(7)),six=plan(6,sites(6)),records=[];
const hist=Array(higher.length).fill(0);
for(const [root,base] of bank.six.entries()){
  const masks=sites(6).map(skip=>{
    const pins=sites(6).filter(i=>i!==skip),sub=plan(6,pins).map(e=>+base[e]);
    let mask=0n;for(let s=0;s<1024;s++){const full=grow(sub,5,s);if(allowed.has(norm(full,six)))mask|=1n<<BigInt(s);}
    return mask;
  });
  const rows=[];
  for(let star=0;star<4096;star++){
    if(!masks.every((m,i)=>Number((m>>BigInt(reduced(star,i)))&1n)===1))continue;
    const outer=grow(base,6,star),match=high.get(norm(outer,direct));assert(match);
    const [idx,perm]=match,inner=higher[idx],inverse=Array(7),k=1+Math.max(...[...inner].map(Number));
    perm.forEach((j,i)=>inverse[j]=i);
    const color=Array(k).fill(-1);let ei=0;
    for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
      let v=outer[edge(7,inverse[i],inverse[j])],c=+inner[ei++];
      assert(color[c]===-1||color[c]===v);color[c]=v;
    }
    assert(color.every(x=>x>=0&&x<4)&&new Set(color).size===k);
    rows.push({star,target:idx,sites:pack(inverse,4).toString(36),colors:pack(color,4).toString(36)});
    hist[idx]++;
  }
  records.push({root,base,masks:masks.map(v=>v.toString(16)),rows});
}
assert.equal(hist.reduce((a,b)=>a+b,0),270);
assert(hist.every(x=>x>0));
const output={stage:"six_to_seven",palette:4,stars_per_root:4096,roots:records.length,
  seven_words:higher,accepted_indices:[0,35],gram_index:36,target_histogram:hist,records};
if(process.argv[3])writeFileSync(process.argv[3],JSON.stringify(output)+"\n");
console.log(JSON.stringify({stars:records.length*4096,hereditary:270,positive:270-hist[36],negative:hist[36],
  six_ordered_normalized_words:allowed.size,seven_ordered_normalized_words:high.size,distinct_targets:hist.length}));
