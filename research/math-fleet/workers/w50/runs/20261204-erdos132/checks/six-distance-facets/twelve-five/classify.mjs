// Exact twelve-site equality-word classification by signed inclusions.
// node twelve-five/classify.mjs <six-distance-facets> [directory for witnesses]
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
import assert from "node:assert/strict";

const root=process.argv[2];
const read=p=>readFileSync(join(root,p),"utf8").replaceAll("\r\n","\n");
const roots=JSON.parse(read("seven-anchor-word-banks.json")).seven;
const sources=read("seven-star-direct/sources.txt").trim().split("\n");
const upper=read("anchored-five-hue.gram").split("\n").filter(x=>x&&!x.startsWith("#")).map(x=>x.split(":")[0]);
const target="001122330114133123012311332021230342100343201201101101101102120111";
const range=n=>Array.from({length:n},(_,i)=>i);
const choose=(a,k)=>k===0?[[]]:a.flatMap((v,i)=>a.length-i<k?[]:choose(a.slice(i+1),k-1).map(t=>[v,...t]));
const permutations=a=>a.length?a.flatMap((v,i)=>permutations(a.filter((_,j)=>i!==j)).map(t=>[v,...t])):[[]];
const edges=range(13).map(n=>choose(range(n),2));
const slot=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-1-a)/2+b-a-1};
const p5=range(8).map(i=>5**i);
const spoke=(s,i)=>Math.floor(s/p5[i])%5;
const unpack=(s,n)=>range(n).map(i=>Math.floor(s/16**i)%16);
const pack=a=>a.reduceRight((z,x)=>16*z+x,0);
function normalize(w){
  const f=Array(5).fill(-1), inverse=[];let value=0;
  for(const c of w){if(f[c]<0){f[c]=inverse.length;inverse.push(c)}value=5*value+f[c]}
  return [value,f,inverse];
}
const shape=sources.map(w=>[(1+Math.sqrt(1+8*w.length))/2,1+Math.max(...Array.from(w,Number))]);
const ids=new Map(sources.map((w,i)=>[w,i]));
function checkMap(hue,n,word,k,sites,colors){
  assert.equal(sites.length*(sites.length-1)/2,word.length);
  assert.equal(colors.length,k);
  assert.equal(new Set(sites).size,sites.length);assert.ok(sites.every(i=>i>=0&&i<n));
  assert.equal(new Set(colors).size,k);assert.ok(colors.every(i=>i>=0&&i<5));
  for(const [i,j] of edges[sites.length])assert.equal(hue(sites[i],sites[j]),colors[Number(word[slot(sites.length,i,j)])]);
}
const rootHue=(r,i,j)=>Number(roots[r].word[slot(7,i,j)]);
function newHue(r,stars,hues,i,j){
  if(i>j) return newHue(r,stars,hues,j,i);
  if(j<7)return rootHue(r,i,j);
  if(i<7)return spoke(stars[j-7],i);
  return hues[(j-7)*(j-8)/2+i-7];
}
const states=roots.map(()=>new Uint8Array(78125));let cylinders=0;
for(const start of [0,6,12,18,24,30]){
  const lines=read("seven-star-direct/roots-"+start+"-"+(start+5)+".pack").trim().split("\n");
  for(const row of lines){
    const [r,mask,tail,id,ps,cs]=row.split("/").map(v=>parseInt(v,36));
    const [n,k]=shape[id],sites=unpack(ps,n),colors=unpack(cs,k);
    let used=0,pad=0;const free=[];
    for(let i=0;i<7;i++)if(mask&(1<<i))pad+=spoke(tail,used++)*p5[i];else free.push(i);
    assert.ok(tail<p5[used]);assert.ok(sites.includes(7));
    assert.equal(sites.filter(i=>i<7).reduce((z,i)=>z|(1<<i),0),mask);
    checkMap((i,j)=>newHue(r,[pad],[],i,j),8,sources[id],k,sites,colors);
    function mark(i,s){if(i===free.length){states[r][s]=1;return}for(let c=0;c<5;c++)mark(i+1,s+c*p5[free[i]])}
    mark(0,pad);cylinders++;
  }
}
const stars=states.map(blocked=>range(78125).filter(s=>!blocked[s]));
const signed=range(6).map(()=>new Map());
for(const n of [4,5]) for(const [id,word] of sources.entries()){
  if(shape[id][0]!==n)continue;
  const old=Array.from(word,Number);
  for(const sites of permutations(range(n))){
    const inv=[];sites.forEach((v,i)=>inv[v]=i);
    const vals=edges[n].map(([i,j])=>old[slot(n,inv[i],inv[j])]);
    const [key,f]=normalize(vals);
    if(!signed[n].has(key))signed[n].set(key,[id,sites,f.slice(0,shape[id][1])]);
  }
}
function lowMap(n,model,subset){
  const [key,,inverse]=normalize(edges[n].map(([u,v])=>model(subset[u],subset[v])));
  const w=signed[n].get(key);
  if(!w)return null;
  return [w[0],w[1].map(i=>subset[i]),w[2].map(c=>inverse[c])];
}
const pre=new Map();
for(const line of read("anchored-inclusions.pack").split("\n")){
  if(!line||line.startsWith("#"))continue;
  const [key,n,,source,ps,cs]=line.split(/\s+/);
  if(n!=="9")continue;
  const [r,codes]=key.split("/"),[ends,hue]=codes.split(":"),[s,t]=ends.split(".").map(Number);
  if(s>t)continue;
  const id=ids.get(upper[Number(source)]),[m,k]=shape[id];
  pre.set([+r,s,t,+hue].join("/"),[id,unpack(parseInt(ps,36),m),unpack(parseInt(cs,36),k)]);
}
const pairCuts=[],pairBanks=[],pairsKey=(s,t)=>s*78125+t;
let pairCount=0;
for(const [r,list] of stars.entries()){
  const bank=new Map();pairBanks.push(bank);
  for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){
    const s=list[i],t=list[j];let allowed=0;pairCount++;
    for(let h=0;h<5;h++){
      const model=(u,v)=>newHue(r,[s,t],[h],u,v);
      let cert=pre.get([r,s,t,h].join("/"));
      for(const n of [4,5])if(!cert)for(const pin of choose(range(7),n-2)){
        cert=lowMap(n,model,[...pin,7,8]);if(cert)break;
      }
      if(cert){
        const [id,ps,cs]=cert;checkMap(model,9,sources[id],shape[id][1],ps,cs);
        pairCuts.push([r,s,t,h,id,pack(ps),pack(cs)]);
      }else allowed|=1<<h;
    }
    bank.set(pairsKey(s,t),allowed);
  }
}
const goal=(i,j)=>Number(target[slot(12,i,j)]);
const counts=(n,model)=>{const f=Array(5).fill(0);for(const [i,j] of edges[n])f[model(i,j)]++;return f};
const degrees=(n,model,i)=>{const f=Array(5).fill(0);for(const j of range(n))if(i!==j)f[model(i,j)]++;return f};
const totalGoal=counts(12,goal), degreeGoal=range(12).map(i=>degrees(12,goal,i));
function identify(model){
  const targetCount=counts(12,model), deg=range(12).map(i=>degrees(12,model,i));
  for(const colors of permutations(range(5))){
    if(!colors.every((c,i)=>totalGoal[i]===targetCount[c]))continue;
    const choices=range(12).map(i=>range(12).filter(j=>colors.every((c,h)=>degreeGoal[i][h]===deg[j][c])));
    const order=range(12).sort((i,j)=>choices[i].length-choices[j].length);
    const map=Array(12).fill(-1), used=new Set();
    function solve(k){
      if(k===12)return map.slice();
      const i=order[k];
      for(const j of choices[i]){
        if(used.has(j)||map.some((v,u)=>v>=0&&colors[goal(i,u)]!==model(j,v)))continue;
        map[i]=j;used.add(j);const hit=solve(k+1);if(hit)return hit;map[i]=-1;used.delete(j);
      }
      return null;
    }
    const sites=solve(0);if(sites)return [sites,colors];
  }
  return null;
}
const windows=range(6).map(n=>choose(range(12),n).filter(s=>s.filter(i=>i>=7).length>=2));
const finalRows=[],fullCuts={},profiles={},levels=Array(6).fill(0);
function conclude(r,chosen,hues){
  const model=(i,j)=>newHue(r,chosen,hues,i,j), number=finalRows.length;
  for(const n of [4,5])for(const window of windows[n]){
    const cert=lowMap(n,model,window);if(!cert)continue;
    const [id,sites,colors]=cert;
    checkMap(model,12,sources[id],shape[id][1],sites,colors);
    fullCuts[n]=1+(fullCuts[n]??0);
    finalRows.push([number,0,id,pack(sites),pack(colors)]);return;
  }
  const hit=identify(model);
  assert.ok(hit,"uncertified survivor at row "+number);
  checkMap(model,12,target,5,...hit);
  const profile=counts(12,model).sort((a,b)=>a-b).join(",");
  profiles[profile]=1+(profiles[profile]??0);
  finalRows.push([number,1,0,pack(hit[0]),pack(hit[1])]);
}
for(const [r,list] of stars.entries()){
  function extend(start,chosen,hues){
    levels[chosen.length]++;
    if(chosen.length===5){conclude(r,chosen,hues);return}
    for(let j=start;j<list.length;j++){
      const s=list[j],allowed=chosen.map(t=>pairBanks[r].get(pairsKey(t,s)));
      if(allowed.includes(0))continue;
      function joinNext(i,extra){
        if(i===allowed.length){extend(j+1,[...chosen,s],[...hues,...extra]);return}
        for(let h=0;h<5;h++)if(allowed[i]&(1<<h))joinNext(i+1,[...extra,h]);
      }
      joinNext(0,[]);
    }
  }
  extend(0,[],[]);
}
const summary={cylinders,roots:roots.length,raw_stars:roots.length*78125,stars:levels[1],
  star_pairs:pairCount,joined_colors:5*pairCount,joined_exclusions:pairCuts.length,
  joined_sources:new Set(pairCuts.map(x=>x[4])).size,levels,full_cuts:fullCuts,profiles,target};
assert.deepEqual(levels,[36,249,600,1183,2639,6186]);
assert.deepEqual(profiles,{"3,12,12,15,24":51});
assert.deepEqual(fullCuts,{5:6135});
if(process.argv[3]){
  const out=process.argv[3];mkdirSync(out,{recursive:true});
  for(const [file,table] of [["pairs",pairCuts],["final",finalRows]]){
    writeFileSync(join(out,file+".pack"),table.map(row=>row.map(x=>x.toString(36)).join("/")).join("\n")+"\n");
  }
}
console.log(JSON.stringify(summary,null,2));
