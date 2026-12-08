// Usage: node verify-eleven-from-seven-words.mjs seven-anchor-word-banks.json [witnesses.json]
// All eight/nine-site rejections use an explicit previously excluded six-site subword.
// No coordinate or numerical result from the seven-site classification is required.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
function anchoredStarTables(five,six,seven) {
  function perms(A){
    if(!A.length)return [[]];return A.flatMap((x,i)=>perms(A.filter((_,j)=>i!==j)).map(s=>[x,...s]));}
  const ix=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1;};
  function induce(w,n,vs){let a=[];for(let j=1;j<vs.length;j++)for(let i=0;i<j;i++)a.push(w[ix(n,vs[i],vs[j])]);return a;}
  function codec(vals){let map=[-1,-1,-1,-1,-1],used=0,id=0;for(const x of vals){if(map[x]<0)map[x]=used++;id=5*id+map[x];}return {map,used,id};}
  function dictionary(tab,cap){const a=new Set(),orders=perms(Array.from({length:tab.n},(_,i)=>i));
    for(const w of tab.patterns)if(Math.max(...w)<cap)for(const vs of orders)a.add(codec(induce(w,tab.n,vs)).id);
    return a;
  }
  const tables={5:dictionary(five,5),6:dictionary(six,4),7:dictionary(seven,4)},accepted=[];
  for(let id=0;id<seven.patterns.length;id++){
    const w=seven.patterns[id];if(Math.max(...w)>=4)continue;
    let freq=Array(5).fill(0);for(const x of w)freq[x]++;
    const tests=[];for(let m=0;m<128;m++){const vs=[0,1,2,3,4,5,6].filter(i=>(m>>i)&1);
      if(vs.length<4||vs.length>6)continue;
      const base=codec(induce(w,7,vs));
      tests.push({vs,...base,ub:vs.length===4?5:4,dict:tables[vs.length+1]});}
    tests.sort((a,b)=>a.vs.length-b.vs.length);
    let hits=[],kroot=Math.max(...w)+1,star=Array(7).fill(0);
    for(let raw=0;raw<78125;raw++){let u=raw,ct=freq.slice();for(let i=0;i<7;i++){star[i]=u%5;u=Math.floor(u/5);ct[star[i]]++;}
      if(ct.some(c=>c>13))continue;
      const okay=tests.every(t=>{let lab=t.map.slice(),used=t.used,x=t.id;for(const i of t.vs){
          const hue=star[i];if(lab[hue]<0)lab[hue]=used++;if(used>t.ub)return true;x=5*x+lab[hue];}
        return t.dict.has(x);
      });if(okay)hits.push(raw);
    }
    accepted.push({id,k:kroot,word:w.join(""),hits});
  }
  return accepted;
}
function extendBase(w,s,cross=[]) {
 const n=(1+Math.sqrt(1+8*w.length))/2, extras=s.length,result=[];
 let idx=0;for(let i=0;i<n;i++){
   for(let j=i+1;j<n;j++)result.push(+w[idx++]);
   for(const star of s)result.push(Math.floor(star/5**i)%5);
 }
 let k=0;for(let i=0;i<extras;i++)for(let j=i+1;j<extras;j++)result.push(cross[k++]);
 return result.join("");
}
function growAnchored(roots,refs,m){
 function perms(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(s=>[v,...s]));}
 function ix(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
 const permsExtra=Array.from({length:5},(_,n)=>perms(Array.from({length:n},(_,i)=>i)));
 function key(stars,matrix,ids){const indices=ids||stars.map((_,i)=>i),n=indices.length;
   const ss=indices.map(i=>stars[i]),sorted=ss.slice().sort((x,y)=>x-y);let low=null;
   for(const q of permsExtra[n]){if(q.some((j,i)=>ss[j]!==sorted[i]))continue;let out="";
     for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let a=indices[q[i]],b=indices[q[j]];out+=matrix[Math.max(a,b)][Math.min(a,b)];}
     if(low===null||out<low)low=out;}return sorted.join(".")+":"+low;}
 const targets=refs[m+7].map(([id,x])=>[id,new Set(x)]),results=[];
 for(let idx=0;idx<roots.length;idx++){const r=roots[idx],target=targets[idx][1],singles=refs[8][idx][1].map(x=>Number(x.slice(0,-1))).sort((a,b)=>a-b);
   const prev= m>2?new Set(refs[m+6][idx][1]):new Set(),pairs=m>2?new Set(refs[9][idx][1]):new Set();
   const all=[],met=new Set(),seen=new Set();let before=0;
   function visit(stars,matrix,lo){
     if(stars.length===m){const tag=key(stars,matrix);if(seen.has(tag))return;seen.add(tag);const [cs,ed]=tag.split(":");
       const st=cs.split(".").map(Number),w=extendBase(r.word,st,[...ed].map(Number));const hist=Array(5).fill(0);for(const c of w)hist[c]++;
       if(hist.some(c=>c>13))return;before++;
       if(target.has(tag))met.add(tag);else all.push({id:r.id+"/"+tag,n:7+m,w});return;
     }
     for(let vi=lo;vi<singles.length;vi++){const st=[...stars,singles[vi]],j=stars.length;
       function edges(row){const i=row.length;if(i<j){for(let c=0;c<5;c++){
           if(m>2&&!pairs.has(st[i]+"."+st[j]+":"+c))continue;edges([...row,c]);}return;}
         const mat=[...matrix,row];
         if(m>2&&st.length===m){for(let d=0;d<m;d++){const ids=st.map((_,k)=>k).filter(k=>k!==d);
           if(!prev.has(key(st,mat,ids)))return;}}
         visit(st,mat,vi);
       }
       edges([]);
     }
   }
   visit([],[],0);if(met.size!==target.size)throw Error("missed reference "+r.id+" m="+m);
   results.push({id:r.id,before,kept:met.size,bad:all});
 }
 return results;
}
function targetedObstructions(patterns,forbidden) {
  function ix(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
  function perm(v){if(!v.length)return [[]];return v.flatMap((x,i)=>perm(v.filter((_,j)=>i!==j)).map(s=>[x,...s]));}
  function slots(n,v){let out=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)out.push(ix(n,v[i],v[j]));return out;}
  const map=new Int8Array(5);
  function normalize(w,edges){map.fill(-1);let k=0,code=0;for(const a of edges){const c=+w[a];if(map[c]<0)map[c]=k++;code=5*code+map[c];}return code;}
  const ps=perm([0,1,2,3,4,5]).map(v=>({v,e:slots(6,v)})),known=new Map();
  forbidden.forEach((w,i)=>{for(const p of ps){const code=normalize(w,p.e);if(!known.has(code))known.set(code,[i,p.v]);}});
  const subsets={};for(const n of [8,9]){let masks=[];for(let m=0;m<1<<n;m++){
    const vs=Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);if(vs.length===6)masks.push([vs,slots(n,vs)]);}subsets[n]=masks;}
  const counts=Array(forbidden.length).fill(0),assignments=[];
  for(const pat of patterns){let found=false;for(const [vs,edges] of subsets[pat.n]){const match=known.get(normalize(pat.w,edges));
      if(match){const [id,perm]=match,ordered=Array(6);perm.forEach((p,i)=>ordered[p]=vs[i]);counts[id]++;assignments.push([pat.id,id,ordered]);found=true;break;}}
    if(!found)throw Error("uncertified word "+pat.id);}
  return {counts,assignments};
}
const bank=JSON.parse(readFileSync(process.argv[2],"utf8"));
const form=(n,xs)=>({n,patterns:xs.map(w=>[...w].map(Number))});
const roots=anchoredStarTables(form(5,bank.five),form(6,bank.six),form(7,bank.seven.map(r=>r.word)));
assert.deepEqual([bank.five.length,bank.six.length,bank.seven.length,bank.auxiliary_obstructions.length],[678,111,36,477]);
const refs={};for(const [n,tag] of [[8,"one"],[9,"two"],[10,"three"],[11,null]])refs[n]=bank.seven.map((r,i)=>[i,tag?r[tag]:[]]);
let rejected=[],sizes=[{size:7,kept:36}];let total=0,kept=0;
for(let i=0;i<roots.length;i++){const ref=new Set(refs[8][i][1]),seen=new Set();
  for(const s of roots[i].hits){const key=s+":";total++;if(ref.has(key)){seen.add(key);kept++;}else rejected.push({n:8,id:i+"/"+key,w:extendBase(roots[i].word,[s])});}
  assert.equal(seen.size,ref.size);}
sizes.push({size:8,before:total,kept});
for(let m=2;m<=4;m++){const cases=growAnchored(roots,refs,m);rejected.push(...cases.flatMap(x=>x.bad));
  sizes.push({size:7+m,before:cases.reduce((v,x)=>v+x.before,0),kept:cases.reduce((v,x)=>v+x.kept,0)});}
assert.deepEqual(sizes,[{size:7,kept:36},{size:8,before:5557,kept:208},{size:9,before:2730,kept:198},
  {size:10,before:7,kept:7},{size:11,before:0,kept:0}]);
const {counts,assignments}=targetedObstructions(rejected,bank.auxiliary_obstructions);
assert.equal(assignments.length,7881);
console.log(JSON.stringify({kept_stages:sizes,certified_rejected:assignments.length,available_grams:counts.length,used_grams:counts.filter(x=>x).length},null,2));
if(process.argv[3])writeFileSync(process.argv[3],JSON.stringify(assignments)+"\n");
