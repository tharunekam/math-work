#!/usr/bin/env node
"use strict";

function allRadialSteinerSystems(){
 const rows=[],triple=[],sign=[],cell=(a,b)=>12*Math.max(a,b)+Math.min(a,b),by=Array.from({length:144},()=>[]),physicalPairs=[];
 for(let b=0;b<12;b++)for(let a=0;a<b;a++)if((a>>1)!==(b>>1))physicalPairs.push(cell(a,b));
 let tag=0;for(let c=2;c<6;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){for(let s=0;s<8;s++){const v=[2*a+(s&1),2*b+((s>>1)&1),2*c+((s>>2)&1)],t=[cell(v[0],v[1]),cell(v[0],v[2]),cell(v[1],v[2])],j=rows.length;rows.push(t);triple.push(tag);sign.push(s);for(const p of t)by[p].push(j);}tag++;}
 const live=new Uint8Array(rows.length).fill(1),open=new Uint8Array(144),count=Int8Array.from(by,a=>a.length),stack=[],trail=[],chosen=new Uint8Array(20),hist={};for(const p of physicalPairs)open[p]=1;let systems=0,nodes=0;
 function restrict(r){const mark=trail.length;for(const p of rows[r]){open[p]=0;for(const j of by[p])if(live[j]){live[j]=0;trail.push(j);for(const q of rows[j])count[q]--;}}chosen[triple[r]]|=1<<sign[r];return mark;}
 function restore(r,mark){chosen[triple[r]]^=1<<sign[r];while(trail.length>mark){const k=trail.pop();live[k]=1;for(const q of rows[k])count[q]++;}for(const p of rows[r])open[p]=1;}
 function rec(level){nodes++;if(level===20){systems++;const z=[0,0,0,0,0,0];for(const mask of chosen){let s=[];for(let i=0;i<8;i++)if(mask&(1<<i))s.push(i);if(s.length===2)z[(s[0]^s[1])===7?2:3]++;else z[s.length===0?0:s.length===1?1:s.length===3?4:5]++;}const k=z.join(',');hist[k]=(hist[k]||0)+1;return;}
  let pivot=-1,min=100;for(const j of physicalPairs)if(open[j]&&count[j]<min){min=count[j];pivot=j;if(!min)return;}
  for(const r of by[pivot])if(live[r]){const t=restrict(r);rec(level+1);restore(r,t);}
 }
 rec(0);return {systems,nodes,hist};
}

function sevenSpectrum(lines){
 const n=13,mate=Array.from({length:n},()=>Array(n).fill(-1));
 for(const [a,b,c]of lines){mate[a][b]=mate[b][a]=c;mate[a][c]=mate[c][a]=b;mate[b][c]=mate[c][b]=a;}
 const base=[0,1,Array.from({length:n},(_,i)=>i).find(v=>v!==0&&v!==1&&v!==mate[0][1])],automorphisms=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(b!==a)for(let c=0;c<n;c++)if(c!==a&&c!==b&&c!==mate[a][b]){
  const src=base.slice(),image=[a,b,c],f=Array(n).fill(-1),inv=Array(n).fill(-1);let ok=true;for(let i=0;i<3;i++){f[src[i]]=image[i];inv[image[i]]=src[i];}
  for(let i=0;i<src.length&&ok;i++)for(let j=0;j<i;j++){const v=mate[src[i]][src[j]],w=mate[f[src[i]]][f[src[j]]];if(f[v]<0&&inv[w]<0){f[v]=w;inv[w]=v;src.push(v);}else if(f[v]!==w){ok=false;break;}}
  if(ok){if(src.length!==13)throw Error('chosen triple does not generate');automorphisms.push(f);}
 }
 const stats={};for(let m=0;m<1<<n;m++){let members=0;for(let v=0;v<n;v++)members+=(m>>v)&1;if(members!==7)continue;
  const on=lines.filter(L=>L.every(v=>(m>>v)&1));let key='other';
  if(on.length===2&&!on[0].some(v=>on[1].includes(v)))key='twoDisjoint';
  if(on.length===3&&on[0].some(v=>on[1].includes(v)&&on[2].includes(v)))key='pencil';
  stats[key]=(stats[key]??0)+1;
 }return {automorphisms:automorphisms.length,stats};
}

function fourCapCatalogue(samples){
 const arcs=new Map(),P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],ids=Array.from({length:13},(_,i)=>i);
 for(const S of samples){const mate=Array.from({length:13},()=>[]);for(const [a,b,c]of S){mate[a][b]=mate[b][a]=c;mate[a][c]=mate[c][a]=b;mate[b][c]=mate[c][b]=a;}
 for(const a of ids)for(const b of ids)if(b!==a)for(const c of ids)if(c!==a&&c!==b&&c!==mate[a][b])for(const d of ids)if(d!==a&&d!==b&&d!==c){const v=[a,b,c,d];const aux=P.map(([i,j])=>mate[v[i]][v[j]]);const w=[...v,...aux];if(new Set(w).size!==10)continue;
 const r=ids.filter(x=>!w.includes(x));let min=null,result=null;for(const x of r)for(const y of r)if(x!==y){const z=r.find(u=>u!==x&&u!==y),order=w.concat([x,y,z]);const normal=S.map(L=>L.map(p=>order.indexOf(p)).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]),s=JSON.stringify(normal);if(!min||s<min){min=s;result=normal;}}arcs.set(min,result);
 }}
 return [...arcs.values()];
}

function arcClasses(A){
 const perms=arr=>arr.length?arr.flatMap(v=>perms(arr.filter(w=>w!==v)).map(r=>[v,...r])):[[]];
 const g=perms([0,1,2,3]),h=perms([10,11,12]),P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
 const rank=S=>S.map(L=>L.slice().sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]).map(L=>L.map(v=>String.fromCharCode(65+v)).join('')).join('');
 const idx=new Map(A.map((S,i)=>[rank(S),i])),seen=new Set(),reps=[];
 for(let i=0;i<A.length;i++)if(!seen.has(i)){const orbit=new Set();for(const p of g){const e=P.map(([a,b])=>4+P.findIndex(([u,v])=>u===Math.min(p[a],p[b])&&v===Math.max(p[a],p[b])));for(const r of h){const map=p.concat(e,r),t=idx.get(rank(A[i].map(L=>L.map(v=>map[v]))));if(t!==undefined)orbit.add(t);}}
  if(!orbit.size)throw Error('identity missing');for(const j of orbit)seen.add(j);reps.push([i,orbit.size]);
 }return reps;
}

function subgroupChoices(){
 const H=[[0]];for(let i=1;i<8;i++)H.push([0,i]);for(let i=1;i<7;i++){const h=[0,i,7,i^7].sort((a,b)=>a-b);if(!H.some(t=>String(t)===String(h)))H.push(h);}
 return H.map(set=>({set,cos:Array.from({length:8},(_,g)=>Math.min(...set.map(h=>g^h)))}));
}

function crossPrivateChoices(H){
 const index=x=>H.findIndex(h=>String(h.set)===String(x)),specs=[];for(let single=0;single<3;single++){const twins=[0,1,2].filter(i=>i!==single);
 for(let j=0;j<8;j++){const h=H[j],offsets=[...new Set(h.cos)].filter(x=>x!==0);
 for(const offset of offsets){const users=Array.from({length:8},(_,i)=>i).filter(i=>h.cos[i]===0||h.cos[i^offset]===0);if(users.length===4&& !users.every(i=>users.includes(i^7)))continue;
 for(let solo=0;solo<H.length;solo++){const maps=[];maps[single]=H[solo].cos.map(x=>8+x);maps[twins[0]]=h.cos;maps[twins[1]]=h.cos.map((_,i)=>h.cos[i^offset]);specs.push({single,j,offset,solo,maps});}}}}
 for(let a=1;a<8;a++)for(let b=1;b<8;b++)if(a!==b&&(a===7||b===7||(a^b)===7))specs.push({a,b,maps:[0,a,b].map(off=>Array.from({length:8},(_,s)=>s^off))});
 return specs;
}

function compressedStyles(templates,reps){
 const P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],styles=[],map=new Map(),layout=[];
 for(const [ix] of reps){const T=templates[ix],row=[];for(let p=0;p<4;p++){const non=P.map((E,i)=>E.includes(p)?-1:i).filter(v=>v>=0),others=T.filter(L=>L.includes(p)&&L.every(v=>v===p||v>=4)).map(L=>L.filter(v=>v!==p).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);if(others.length!==3)throw Error('unexpected rooted style');const key=JSON.stringify([p,others]);if(!map.has(key)){map.set(key,styles.length);styles.push({p,non,others});}row.push(map.get(key));}layout.push({ix,row});}
 return {styles,layout};
}

function prepareStar(style,code){
 const P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],words=[0,3,5,6,9,10,12,15],{non,others}=style,edge=[];
 function value(v,g){if(v>=10)return 60+(v-10)*8+g;const e=v-4,pos=non.indexOf(e),m=(code>>(pos*2))&3,[i,j]=P[e],x=(words[g]>>i)&1,y=(words[g]>>j)&1;return 4+4*e+(m===0?x+2*y:m===1?x:m===2?y:x^y);}
 for(let g=0;g<8;g++)for(const [a,b] of others)edge.push(value(a,g),value(b,g));return edge;
}

function testStarCore(edges,priv,workspace){
 const {par,size,active,first,form}=workspace;active.length=0;
 function set(v){if(par[v]===-1){par[v]=v;size[v]=1;active.push(v);}}
 function root(v){while(par[v]!==v)v=par[v];return v;}
 let fail=false,n=0;
 for(let j=0;j<48;j+=2){const aa=edges[j],bb=edges[j+1],a=aa<60?aa:priv[aa-60],b=bb<60?bb:priv[bb-60];set(a);set(b);const x=root(a),y=root(b);if(x!==y){par[y]=x;size[x]+=size[y];if(size[x]>5){fail=true;break;}}first[n++]=a;}
 if(!fail){for(let k=0;k<24;k+=3){let a=root(first[k]),b=root(first[k+1]),c=root(first[k+2]);if(a===b||b===c||a===c){fail=true;break;}}}
 if(!fail){let n2=0,n3=0,n4=0;for(const v of active)if(par[v]===v){if(size[v]===2)n2++;if(size[v]>=3)n3++;if(size[v]>=4)n4++;}if(n3+Math.ceil(Math.max(0,n2-n3+n4)/2)>10)fail=true;}
 for(const v of active)par[v]=-1;return !fail;
}

function computePairTable(T,privateMap){
 const mate=Array.from({length:13},()=>new Int8Array(13));for(const [a,b,c]of T){mate[a][b]=mate[b][a]=c;mate[a][c]=mate[c][a]=b;mate[b][c]=mate[c][b]=a;}
 const result=new Uint8Array(64);
 for(let mask=0;mask<64;mask++){
  const map=[0,1,2,3,...Array.from({length:6},(_,i)=>(mask>>i)&1?4+i:-1),...privateMap.map(x=>x<0?-1:10+x)],common=map.map((v,i)=>v<0?-1:i).filter(v=>v>=0);
  if(common.length>9&&common.length<13)continue;const seen=new Set(),image=new Set(map.filter(v=>v>=0));let ok=true;
  for(let j=1;j<common.length&&ok;j++)for(let i=0;i<j;i++){const a=common[i],b=common[j],x=mate[a][b],y=mate[map[a]][map[b]];
   if(map[x]>=0||image.has(y)){if(map[x]!==y){ok=false;break;}}
   else{const key=13*x+y;if(seen.has(key)){ok=false;break;}seen.add(key);}
  }if(ok)result[mask]=1;
 }return result;
}

function fourPairMasks(){
 const P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],words=[0,3,5,6,9,10,12,15],mask=Array.from({length:8},()=>new Uint8Array(4096));
 for(let g=1;g<8;g++)for(let m=0;m<4096;m++){for(const [e,[i,j]]of P.entries()){const x=(words[g]>>i)&1,y=(words[g]>>j)&1,md=(m>>(2*e))&3,v=md===0?x+2*y:md===1?x:md===2?y:x^y;if(!v)mask[g][m]|=1<<e;}}
 return mask;
}

function pairBackbone(privates,templates,reps){
 const types=new Map(),all=[],priv=privates.map(map=>Array.from({length:8},(_,g)=>{const f=map.map(arr=>map.findIndex(row=>row[g]===arr[0]));const k=f.join(',');if(!types.has(k)){types.set(k,all.length);all.push(f);}return types.get(k);}));
 const flags=reps.map(([ix])=>all.map(f=>computePairTable(templates[ix],f)));return {priv,flags,types:all};
}

function symmetricFourCapModel(template){
 const P=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],words=[0,3,5,6,9,10,12,15];
 return words.map((m,s)=>template.map(L=>L.map(v=>{if(v<4)return v;if(v<10){const [i,j]=P[v-4];return 4+4*(v-4)+((m>>i)&1)+2*((m>>j)&1);}return 28+3*s+(v-10);})));
}

function foldedFourCore(sections,modes,privateMap){
 return sections.map(S=>S.map(L=>L.map(v=>{
  if(v<4)return v;if(v>=28)return privateMap?28+privateMap[(v-28)%3][Math.floor((v-28)/3)]:v;
  const edge=(v-4)>>2,s=(v-4)%4,mode=modes[edge],x=s&1,y=s>>1;
  return 4+4*edge+(mode===0?s:mode===1?x:mode===2?y:x^y);
 })));
}

function signsForEight(a,modes,privateMap){
 const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],words=[0,3,5,6,9,10,12,15],neg=Array.from({length:8},()=>[]),sites=new Map();
 for(let g=0;g<8;g++){const w=words[g];for(let x=0;x<4;x++)if((w>>x)&1)neg[g].push(x);
  for(const [e,[i,j]]of pairs.entries()){const x=(w>>i)&1,y=(w>>j)&1,mode=modes[e],v=mode===0?x+2*y:mode===1?x:mode===2?y:x^y,sign=mode===0?0:mode===1?y:x;
   if(sign)neg[g].push(4+4*e+v);}
  for(let k=0;k<3;k++){const d=28+privateMap[k][g];if(!sites.has(d))sites.set(d,[]);sites.get(d).push(g);}
 }
 for(const [v,G]of sites){const assigned=new Map();for(const s of G)if(!assigned.has(s)){assigned.set(s,0);const stack=[s];while(stack.length){const i=stack.pop();for(const j of G)if(i!==j&&(i^j)!==7){const val=1-assigned.get(i);if(assigned.has(j)){if(assigned.get(j)!==val)throw Error('impossible sign graph');}else{assigned.set(j,val);stack.push(j);}}}}
  if(G.length===2&&(G[0]^G[1])===7)assigned.set(G[1],1);
  for(const [s,bit]of assigned)if(bit)neg[s].push(v);
 }return neg;
}

// These are labeled local examples. The orbit count below certifies their exhaustion.
const samples = [[[12,0,1],[12,2,3],[12,4,5],[12,6,7],[12,8,9],[12,10,11],[0,2,4],[0,3,6],[0,5,8],[0,7,10],[0,9,11],[1,3,5],[2,5,7],[5,6,11],[5,9,10],[1,2,9],[4,6,9],[3,7,9],[2,8,11],[2,6,10],[1,6,8],[4,7,8],[1,7,11],[1,4,10],[3,4,11],[3,8,10]],[[12,0,1],[12,2,3],[12,4,5],[12,6,7],[12,8,9],[12,10,11],[0,2,4],[0,3,6],[0,5,8],[0,7,10],[0,9,11],[3,5,7],[1,3,9],[4,7,9],[3,8,10],[3,4,11],[1,4,8],[4,6,10],[1,7,11],[2,7,8],[6,8,11],[2,5,11],[1,2,6],[1,5,10],[5,6,9],[2,9,10]]];
const rooted = allRadialSteinerSystems();
const local = samples.map(sevenSpectrum);
const factorial = n => n < 2 ? 1 : n * factorial(n - 1);
const allLabeled = rooted.systems * factorial(12) / (factorial(6) * 64);
const fromTwoTypes = local.reduce((sum, t) => sum + factorial(13) / t.automorphisms, 0);
if (allLabeled !== fromTwoTypes || local[0].automorphisms === local[1].automorphisms) {
  throw Error("local type exhaustion did not close");
}

const templates = fourCapCatalogue(samples);
const representatives = arcClasses(templates);
const subgroups = subgroupChoices();
const privateMaps = [];
for (const a of subgroups) for (const b of subgroups) for (const c of subgroups) {
  privateMaps.push([a.cos, b.cos.map(x => 8+x), c.cos.map(x => 16+x)]);
}
for (const spec of crossPrivateChoices(subgroups)) privateMaps.push(spec.maps);
const skeleton = compressedStyles(templates, representatives);
const prepared = skeleton.styles.map(style =>
  Array.from({length:64}, (_, code) => prepareStar(style,code)));
const localCodes = [];
for (let p=0; p<4; p++) {
  const nonincident = skeleton.styles.find(t => t.p === p).non;
  localCodes.push(Uint8Array.from({length:4096}, (_,mask) =>
    nonincident.reduce((code, edge, i) => code | (((mask >> (2*edge)) & 3) << (2*i)), 0)));
}
const pairTests = pairBackbone(privateMaps, templates, representatives);
const pairMasks = fourPairMasks();
const scratch = {par:new Int8Array(66).fill(-1),size:new Uint8Array(66),
  active:[],first:new Uint8Array(24)};
let starsPassed = 0;
const finalCandidates = [];
for (let q=0; q<privateMaps.length; q++) {
  const privateLabels = privateMaps[q].flat().map(i => 28+i);
  const starFlags = prepared.map(style => Uint8Array.from(style,
    edges => testStarCore(edges, privateLabels, scratch) ? 1 : 0));
  const counts = starFlags.map(bits => bits.reduce((a,b) => a+b,0));
  for (let k=0; k<skeleton.layout.length; k++) {
    const {ix,row} = skeleton.layout[k];
    if (row.some(style => counts[style] === 0)) continue;
    const at = row.map(style => starFlags[style]);
    const pairAt = pairTests.priv[q].map(type => pairTests.flags[k][type]);
    for (let mask=0; mask<4096; mask++) {
      if (row.some((_,p) => !at[p][localCodes[p][mask]])) continue;
      starsPassed++;
      let valid = true;
      for (let g=1; g<8; g++) if (!pairAt[g][pairMasks[g][mask]]) {
        valid=false;
        break;
      }
      if (!valid) continue;
      const modes = Array.from({length:6}, (_,e) => (mask >> (2*e)) & 3);
      const raw = symmetricFourCapModel(templates[ix]);
      const sections = foldedFourCore(raw, modes, privateMaps[q]);
      const neg = signsForEight(templates[ix], modes, privateMaps[q]);
      const signatures = new Map();
      for (let g=0; g<8; g++) for (const L of sections[g]) {
        if (L.some(x => x >= 28)) continue; // The final certificate uses no private rays.
        const dirs=L.slice().sort((a,b) => a-b), key=dirs.join(",");
        const signs=dirs.map(d => Number(neg[g].includes(d))).join("");
        if (!signatures.has(key)) signatures.set(key,new Set());
        signatures.get(key).add(signs);
      }
      const contradictions = [...signatures].filter(([_,signs]) => signs.size > 2)
        .map(([directions,signs]) => ({directions,signs:[...signs].sort()}));
      if (!contradictions.length) throw Error("a candidate survives the physical sign test");
      finalCandidates.push({template:ix,privateMap:q,modes,contradictions});
    }
  }
}
const receipt = {
  localRootedSystems:rooted.systems, allLabeledLocalSystems:allLabeled,
  localProfiles:local, orderedCoreTemplates:templates.length,
  corePermutationClasses:representatives.length, privateMaps:privateMaps.length,
  normalizedCandidates:representatives.length*4096*privateMaps.length,
  starsPassed, pairConsistent:finalCandidates.length, finalCandidates
};
if (receipt.normalizedCandidates!==453603328 || starsPassed!==8615872 ||
    finalCandidates.length!==8) throw Error("unexpected census");
console.log(JSON.stringify(receipt,null,2));
