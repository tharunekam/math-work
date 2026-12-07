"use strict";
function model(n) {
 const triples=[],pairs=[],quad=[],pm=[],tm=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pm.push([i,j]);pairs.push(1<<i|1<<j);for(let k=j+1;k<n;k++){triples.push(1<<i|1<<j|1<<k);tm.push([i,j,k]);}}
 const index=new Map(triples.map((t,i)=>[t,i])),face=pm.map(([a,b])=>tm.map((t,i)=>t.includes(a)&&t.includes(b)?i:-1).filter(i=>i>=0));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)quad.push([index.get(1<<a|1<<b|1<<c),index.get(1<<a|1<<b|1<<d),index.get(1<<a|1<<c|1<<d),index.get(1<<b|1<<c|1<<d)]);
 return {n,triples,pairs,quad,pm,tm,face,index};
}
function checkWord(M,w,e) {
 const flags=Uint8Array.from(w,c=>c==="1"?1:c==="0"?0:2);if(flags.length!==M.triples.length||flags.some(x=>x>1)||flags.reduce((a,b)=>a+b,0)!==e)throw Error("ordinary word size");
 for(let i=0;i<M.quad.length;i++){const Q=M.quad[i];if(flags[Q[0]]&&flags[Q[1]]&&flags[Q[2]]&&flags[Q[3]])throw Error("ordinary tetrahedron");}
 return flags;
}
function spectrum(n,e,words){
 const M=model(n),hist=Array(n-1).fill(0),wit={};for(const [index,w] of words.entries()){
 const f=checkWord(M,w,e);for(let j=0;j<M.pairs.length;j++){const p=M.pm[j];let d=0;for(const v of M.face[j])d+=f[v];hist[d]++;
 if(!wit[d]){const order=[...p,...Array.from({length:n},(_,i)=>i).filter(x=>!p.includes(x))],bit=new Map(order.map((x,i)=>[x,1<<i]));wit[d]={ordinary:e,mark:p,index,edges:M.tm.filter((_,i)=>f[i]).map(q=>q.reduce((s,v)=>s|bit.get(v),0)).sort((a,b)=>a-b)};}
 }}return {n,e,types:words.length,quadruples:M.quad.length*words.length,pairs:M.pairs.length*words.length,hist,wit};
}
function centreDegrees(n,words,limits){
 const M=model(n),all=(1<<n)-1,size=new Uint8Array(all+1);for(let m=1;m<=all;m++)size[m]=1+size[m&(m-1)];const rec=limits.map(k=>({k,maxDegree:null,count:0,witness:null}));let searchNodes=0,marked=Array(n).fill(0);
 for(const [index,w] of words.entries()){const degree=Array(n).fill(0),g=Array.from({length:n},(_,z)=>Array.from({length:n},(_,x)=>all&~(1<<z)&~(1<<x)));M.tm.forEach(([a,b,c],i)=>{if(w[i]==="1"){degree[a]++;degree[b]++;degree[c]++;g[a][b]&=~(1<<c);g[a][c]&=~(1<<b);g[b][a]&=~(1<<c);g[b][c]&=~(1<<a);g[c][a]&=~(1<<b);g[c][b]&=~(1<<a);}});
 for(let z=0;z<n;z++){let best=0,X=0;function visit(m,p){searchNodes++;if(size[m]>best){best=size[m];X=m;}for(;p&&size[m]+size[p]>best;p&=p-1){const bit=p&-p,v=31-Math.clz32(bit);visit(m|bit,p&g[z][v]);}}visit(0,all^(1<<z));marked[best]++;
 for(const r of rec)if(best>=r.k&&(r.maxDegree===null||degree[z]>=r.maxDegree)){if(r.maxDegree!==degree[z]){r.maxDegree=degree[z];r.count=0;r.witness={index,z,X};}r.count++;}}}
 return {n,types:words.length,searchNodes,independenceHistogram:marked,markedDegree:rec};
}
function build(n,word,outsiders,duplicate){
 const old=model(n),target=model(n+2),pid=new Map(old.pairs.map((p,i)=>[p,i])),mark=o=>o.reduce((s,i)=>s|1<<i,0),both=new Set(duplicate.map(v=>pid.get(mark(v)))),E=old.tm.filter((_,i)=>word[i]==="1"),clauses=E.map(([a,b,c])=>[[a,b],[a,c],[b,c]].map(p=>pid.get(mark(p))).filter(j=>!both.has(j)));if(clauses.some(t=>t.length<2))throw Error("duplicated pair conflict");let nodes=0;
 function solve(v){nodes++;while(true){let fixed=false,undone=0;const score=new Int32Array(v.length);for(const C of clauses)for(const sign of [1,-1]){let yes=false,open=0,t=-1;for(const i of C){if(v[i]===sign){yes=true;break;}if(!v[i]){open++;t=i;}}if(yes)continue;undone++;if(!open)return null;if(open===1){v[t]=sign;fixed=true;}else for(const i of C)if(!v[i])score[i]+=open===2?12:1;}if(!undone)return v;if(fixed)continue;let x=-1,best=-1;for(let i=0;i<v.length;i++)if(!v[i]&&score[i]>best){x=i;best=score[i];}for(const sign of [1,-1]){const m=v.slice();m[x]=sign;const pos=solve(m);if(pos)return pos;}return null;}}
 const start=new Int8Array(old.pairs.length);for(const i of both)start[i]=2;start[start.findIndex(x=>!x)]=1;const val=solve(start);if(!val)throw Error("no colouring for supplied witness");
 const F=E.map(q=>mark(q.map(x=>x+2)));for(let i=0;i<n;i++)if(!outsiders.includes(i))F.push(3|1<<(2+i));old.pm.forEach(([a,b],i)=>{const ab=1<<(a+2)|1<<(b+2);if(val[i]>=0)F.push(ab|1);if(val[i]<0||val[i]===2)F.push(ab|2);});
 const edges=F.sort((a,b)=>a-b);return {E:edges.length,c:edges.filter(t=>(t&3)===3).length,nodes,edges};
}
function fullStar(oldN,expected){const M=model(oldN),q=Math.floor(oldN/3);for(let a=q;a<=q+1;a++)for(let b=q;b<=q+1;b++){const c=oldN-a-b;if(c<q||c>q+1)continue;const colors=[...Array(a).fill(0),...Array(b).fill(1),...Array(c).fill(2)];const F=[],C=oldN+2;const red=(x,y)=>x===y?x===2:x===1||y===1;for(let i=0;i<oldN;i++){F.push(3|1<<(2+i));for(let j=i+1;j<oldN;j++)F.push((red(colors[i],colors[j])?1:2)|1<<(2+i)|1<<(2+j));}
 let oldE=0;for(const t of M.tm){const k=[0,0,0];for(const v of t)k[colors[v]]++;if(k.every(p=>p===1)||k.some((p,i)=>p===2&&k[(i+1)%3]===1)){oldE++;F.push(t.reduce((s,v)=>s|1<<(v+2),0));}}if(oldE===expected)return F.sort((a,b)=>a-b);}throw Error("cyclic core mismatch");}
function glue(all,extras){
 const result={},values={14:[216,217,218,219,220,220,220,220,220,220,219,217,214],15:[270,271,272,273,274,275,275,275,275,275,274,272,269,265]};
 for(const n of [14,15]){const nvalue=values[n],low=n===14?4:5,levels=n===14?[all[219],all[220]]:[all[273],all[274],all[275]],top=levels[levels.length-1],best={};for(const tier of levels)Object.assign(best,tier.wit);
 const w={};for(let c=0;c<low;c++){const F=top.wit[low].edges,keep=F.filter(x=>(x&3)===3).slice(0,c);w[c]=F.filter(x=>(x&3)!==3||keep.includes(x));}for(const [c,entry] of Object.entries(best))if(+c>=low)w[c]=entry.edges;
 if(n===14){w[11]=build(12,extras.word136,[0],Array.from({length:12},(_,i)=>i).filter(i=>2352>>i&1).map(i=>[0,i])).edges;w[12]=fullStar(12,136);}else{w[11]=build(13,extras.word174,[10,12],[[0,12],[1,12],[2,12],[3,10],[4,10],[5,12],[6,10],[7,12],[9,10]]).edges;w[12]=build(13,extras.word174,[3],Array.from({length:13},(_,i)=>i).filter(i=>5712>>i&1).map(i=>[3,i])).edges;w[13]=fullStar(13,174);}
 const M=model(n);for(const [s,edges] of Object.entries(w)){const c=+s,S=new Set(edges);if(S.size!==nvalue[c]||edges.length!==nvalue[c]||edges.filter(t=>(t&3)===3).length!==c)throw Error("prescribed witness count");checkWord(M,M.triples.map(x=>S.has(x)?"1":"0").join(""),nvalue[c]);}result[n]={values:nvalue,witnesses:w,checkedQuadruples:M.quad.length*Object.keys(w).length};}return result;
}
"use strict";

// Independent replay of the centre marks. Divide the vertex set in two,
// compute every maximum right-half independent set by finite subset DP,
// then join each independent left-half subset to its allowed right half.
function splitLinkScan(n, words) {
  const leftSize = n >> 1;
  const rightSize = n - leftSize;
  const leftLimit = 1 << leftSize;
  const rightLimit = 1 << rightSize;
  const lowBitVertex = mask => 31 - Math.clz32(mask & -mask);
  const histogram = Array.from({length:n}, () => Array(n*n).fill(0));
  const edges = [];
  for (let a=0; a<n; ++a)
    for (let b=a+1; b<n; ++b)
      for (let c=b+1; c<n; ++c)
        edges.push([a,b,c]);
  const link = Array.from({length:n}, () => new Uint16Array(n));
  const degree = new Uint16Array(n);
  const rightAlpha = new Uint8Array(rightLimit);
  const leftNeighbors = new Uint16Array(leftLimit);
  const leftCard = new Int8Array(leftLimit);
  const all = (1<<n)-1;
  let centres = 0;
  for (const word of words) {
    degree.fill(0);
    for (const row of link) row.fill(0);
    for (let idx=0; idx<edges.length; ++idx) {
      if (word.charCodeAt(idx)!==49) continue;
      const [a,b,c] = edges[idx];
      degree[a]++; degree[b]++; degree[c]++;
      link[a][b] |= 1<<c; link[a][c] |= 1<<b;
      link[b][a] |= 1<<c; link[b][c] |= 1<<a;
      link[c][a] |= 1<<b; link[c][b] |= 1<<a;
    }
    for (let z=0; z<n; ++z) {
      const adj = link[z];
      const rightAllowed = ((all ^ 1<<z) >> leftSize) & (rightLimit-1);
      for (let mask=1; mask<rightLimit; ++mask) {
        const v = lowBitVertex(mask);
        const rest = mask & (mask-1);
        const include = 1+rightAlpha[rest & ~(adj[leftSize+v] >> leftSize)];
        rightAlpha[mask] = Math.max(rightAlpha[rest],include);
      }
      let maximum = rightAlpha[rightAllowed];
      for (let mask=1; mask<leftLimit; ++mask) {
        const v = lowBitVertex(mask);
        const rest = mask & (mask-1);
        leftNeighbors[mask] = leftNeighbors[rest] | adj[v];
        if (leftCard[rest]<0 || ((rest & adj[v])!==0) || v===z) {
          leftCard[mask] = -1;
          continue;
        }
        leftCard[mask] = leftCard[rest]+1;
        const bestRight = rightAlpha[rightAllowed & ~(leftNeighbors[mask] >> leftSize)];
        maximum = Math.max(maximum, leftCard[mask]+bestRight);
      }
      histogram[maximum][degree[z]]++;
      centres++;
    }
  }
  return {order:n,types:words.length,centres,
    byAlpha:histogram.map((row,alpha)=>({
      alpha,
      degrees:Object.fromEntries(row.flatMap((count,i)=>count?[[i,count]]:[]))
    })).filter(entry=>Object.keys(entry.degrees).length)};
}

if (typeof module !== "undefined" && require.main === module) {
  const {execFileSync} = require("node:child_process");
  const {gunzipSync} = require("node:zlib");
  const fs = require("node:fs");
  const path = require("node:path");
  const repository = process.argv[2];
  const output = process.argv[3];
  if (!repository || !output) throw Error("Usage: node replay.js /path/to/math-work output-directory");
  fs.mkdirSync(output,{recursive:true});
  const inputs = {
  "12": [
    "a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4",
    "uniform-thirteen/independent-replay/order12.json.gz"
  ],
  "174": [
    "f5e08c85697be5f82cf867a77c0e66c370926f6a"
  ],
  "219": [
    "ee1de13a905c2f17aaaa87d410d86acc6e5967d8",
    "sixteen/272-via219-holes/ordinary219.txt.gz"
  ],
  "220": [
    "57cf51797ba3bd9ac1fa52c32d5a7ede36f44766"
  ],
  "273": [
    "867edc6ce551acdcaf65df8412b755c89551928a",
    "sixteen/ordinary273-generation/ordinary273.txt.gz"
  ],
  "274": [
    "8fac6197c01e184b08e8e3ea4d1832b4155132d1"
  ],
  "275": [
    "30ed884ef24c8f95d9d9dcfa35dcf0fa00b55601"
  ]
};
  function fetchText(e) {
    const [oid,gzipPath] = inputs[e];
    const raw = execFileSync("git",["-C",repository,"cat-file","blob",oid],{maxBuffer:100*1024*1024});
    return (gzipPath ? gunzipSync(raw) : raw).toString("utf8");
  }
  function save(name,obj) {
    fs.writeFileSync(path.join(output,name),JSON.stringify(obj,null,2)+"\n");
  }
  const all = {};
  const marks = {};
  for (const e of [219,220,273,274,275]) {
    const n = e<250 ? 14 : 15;
    const words = fetchText(e).trim().split(/\s+/);
    all[e] = spectrum(n,e,words);
    if (n===14) {
      const branch = centreDegrees(n,words,[5,6]);
      const subset = splitLinkScan(n,words);
      for(const r of subset.byAlpha) {
        if (Object.values(r.degrees).reduce((x,y)=>x+y,0)!==branch.independenceHistogram[r.alpha])
          throw Error("Centre independence mismatch at "+e+", "+r.alpha);
      }
      for(const r of branch.markedDegree) {
        const entries = subset.byAlpha.filter(a=>a.alpha>=r.k).flatMap(row=>Object.entries(row.degrees));
        const max = entries.length ? Math.max(...entries.map(([d])=>+d)) : null;
        const count = entries.filter(([d])=>+d===max).reduce((s,[,v])=>s+v,0);
        if (r.maxDegree!==max || r.count!==count)throw Error("Marked maximum mismatch at "+e+", "+r.k);
      }
      marks[e] = {branch,subset};
    }
  }
  const old12=JSON.parse(fetchText(12));
  const oldMarks = Object.fromEntries([134,135,136].map(e=>[e,splitLinkScan(12,old12["s12e"+e])]));
  const word174=fetchText(174).trim().split(/\s+/)[0];
  const complete=glue(all,{word136:old12.s12e136[0],word174});
  save("catalogues.json",all);
  save("centre-marks.json",marks);
  save("old12-marks.json",oldMarks);
  save("prescribed-spectra.json",complete);
}
