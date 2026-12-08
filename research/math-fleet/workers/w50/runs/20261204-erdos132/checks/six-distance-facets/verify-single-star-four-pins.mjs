// node verify-single-star-four-pins.mjs seven-anchor-word-banks.json single-star-four-pin-masks.json single-star-orders.json single-star-four-pin-embeddings.pack four-hue-seven.gram anchored-five-hue.gram
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const text=i=>readFileSync(process.argv[i],"utf8");
const bank=JSON.parse(text(2)),packet=JSON.parse(text(3)),order=JSON.parse(text(4)),rawMaps=text(5);
const gram=i=>text(i).split(/\r?\n/).filter(s=>s&&!s.startsWith("#")).map(s=>s.split(":")[0]);
const bad=gram(6).filter(w=>w.length===15).concat(gram(7).filter(w=>w.length===15));
const read36=s=>{let z=0n;for(const c of s)z=36n*z+BigInt(parseInt(c,36));return z;};
const unpack=(s,m)=>{let z=read36(s);return Array.from({length:m},()=>{let a=Number(z%16n);z/=16n;return a});};
const pins=m=>Array.from({length:7},(_,i)=>i).filter(i=>m>>i&1);
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
function colex(n,vs){const p=[];for(let j=1;j<vs.length;j++)for(let i=0;i<j;i++)p.push(edge(n,vs[i],vs[j]));return p;}
function permutations(q){return q.length?q.flatMap((x,i)=>permutations(q.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];}
function canonical(edges){let f=[-1,-1,-1,-1,-1],next=0,code=0;for(const x of edges){if(f[x]<0)f[x]=next++;code=5*code+f[x];}return code;}
const dictionary=new Set();const perms=permutations([0,1,2,3,4]).map(p=>colex(5,p));
for(const w of bank.five)for(const p of perms)dictionary.add(canonical(p.map(j=>+w[j])));
const witness=new Map(),used=new Set();
for(const row of rawMaps.trim().split(/\r?\n/)){const [rr,ss,gg,sv,sc]=row.split(" "),r=+rr,s=+ss,g=+gg,id=r+"/"+s;
  assert(!witness.has(id));const old=bank.seven[r].word,w=bad[g],k=1+Math.max(...[...w].map(Number));
  const v=unpack(sv,6),f=unpack(sc,k);
  assert(new Set(v).size===6&&v.every(x=>x<8)&&new Set(f).size===k&&f.every(x=>x<5));
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
    let a=v[i],b=v[j];if(a>b)[a,b]=[b,a];
    const hue=b<7 ? +old[edge(7,a,b)] : Math.floor(s/5**a)%5;
    assert.equal(hue,f[+w[edge(6,i,j)]]);
  }
  witness.set(id,g);used.add(g);
}
let nodes=0,passing=0,positive=0,negative=0,checkedMasks=0;const activated=new Set;
for(const root of packet.roots){
  const r=root.root,base=bank.seven[r].word,orderRow=order[r],sequence=orderRow.order;
  assert.equal(base,root.base);assert.equal(new Set(sequence).size,7);
  const freq=Array(5).fill(0);for(const z of base)freq[+z]++;
  const cuts=root.cuts.map(([mask,s])=>{
    const v=pins(mask),t=BigInt("0x"+s),p=colex(7,v).map(i=>+base[i]);
    const allowed=new Uint8Array(625);
    for(let y=0;y<625;y++){
      const colors=Array.from({length:4},(_,i)=>Math.floor(y/5**i)%5);
      const yes=Number((t>>BigInt(y))&1n);
      assert.equal(yes,dictionary.has(canonical(p.concat(colors)))?1:0);
      allowed[y]=yes;checkedMasks++;
    }
    return {v,mask,allowed,level:Math.max(...v.map(p=>sequence.indexOf(p)))+1};
  });
  const stages=Array.from({length:8},(_,k)=>cuts.filter(q=>q.level===k));
  const good=new Set(bank.seven[r].one.map(s=>+s.slice(0,-1))),actual=new Set;
  const counts=[1,0,0,0,0,0,0,0],ds=Array(7).fill(0),f=freq.slice();let visited=0;
  function check(j,code){
    if(j===7){
      passing++;actual.add(code);
      if(good.has(code)){positive++;assert(!witness.has(r+"/"+code));}
      else{negative++;const key=r+"/"+code;assert(witness.has(key));activated.add(key);}
      return;
    }
    const p=sequence[j];
    for(let x=0;x<5;x++){
      nodes++;visited++;ds[p]=x;f[x]++;
      if(f[x]<=13&&stages[j+1].every(q=>q.allowed[q.v.reduceRight((z,i)=>5*z+ds[i],0)])){
        counts[j+1]++;check(j+1,code+x*5**p);
      }
      f[x]--;
    }
  }
  check(0,0);
  assert.deepEqual(counts,orderRow.prefix_counts);assert.equal(visited,orderRow.visited_children);
  assert.equal(actual.size,root.passing);assert([...good].every(s=>actual.has(s)));
}
assert.deepEqual([nodes,passing,positive,negative,activated.size,witness.size,used.size,checkedMasks],[292720,14948,208,14740,14740,14740,1106,737500]);
console.log(JSON.stringify({all_raw_seven_pin_stars:36*5**7,partial_children: nodes,checked_four_pin_mask_entries:checkedMasks,
  remaining:passing,retained:positive,Gram_exclusions:negative,used_six_site_identities:used.size},null,2));
