'use strict';
const fs=require('fs'),path=require('path'),{oneFixedWords}=require('./five-circular-eight-three-one-fixed.js'),{twoFixedWords}=require('./five-circular-eight-three-two-fixed.js');
const edges=[[null,0,3,2],[0,null,2,3],[3,2,null,1],[2,3,1,null]];
function inventory(){
 const one=oneFixedWords(),two=twoFixedWords(),lookup=[one,two].map(B=>new Map(B.records.map((r,i)=>[r.word.join(),i]))),groups=[];
 for(const first of [0,2])for(const di of [0,1])for(const dj of [0,1]){
 const last=2-first,g=[first+di,first+1-di,last+dj,last+1-dj],h=[edges[g[0]][g[1]],edges[g[2]][g[3]],edges[g[0]][g[3]],edges[g[0]][g[2]],...g.map(i=>4+i)];groups.push({g,h,swap:first===2});}
 const out=[];
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++){
  const w=[a,b,c,d];if(new Set(w).size!==4)continue;const ix=[0,1,2,3].filter(i=>w[i]<4);if(ix.length!==1&&ix.length!==2)continue;
  if(ix.length===2&&edges.some(row=>ix.every(i=>row[i]===w[i])))continue;
  const tests=[];for(const {g,h,swap} of groups){const n=g.map(i=>h.indexOf(w[i]));let code;
   if(ix.length===1){if(n[3]>=4)continue;code=[n[3],n[0]-4,n[1]-4,n[2]-4];}
   else if(n[0]<4&&n[1]<4)code=[0,n[0],n[1],n[2]-4,n[3]-4];
   else if(n[0]<4&&n[2]<4)code=[1,n[0],n[2],n[1]-4,n[3]-4];else continue;
   const kind=ix.length-1,id=lookup[kind].get(code.join());if(id===undefined)throw Error('uncovered normalized word');tests.push({kind,id,swap});
  }if(!tests.length)throw Error('word has no transform');out.push({word:w,tests});}
 return out;}
function tables(folder){const roots=['five-circular-eight-three-one-fixed','five-circular-eight-three-two-fixed/distinct'];return roots.map(root=>['','reverse'].map(dir=>{const d=path.join(folder,root,dir),m=new Map();if(!fs.existsSync(d))return m;for(const f of fs.readdirSync(d).sort())if(/^rows-\d+\.json$/.test(f))for(const row of JSON.parse(fs.readFileSync(path.join(d,f)))){if(!row.wild)m.set(row.id,new Set(row.polys.map(p=>p.join())));}return m;}));}
function combine(table,options={}){const minimum=options.minimum||8,words=inventory().filter(w=>options.kind===undefined||w.tests[0].kind===options.kind),polyMap=new Map(),key=p=>{if(!polyMap.has(p))polyMap.set(p,polyMap.size);return polyMap.get(p);},rows=[];
 for(const w of words){const sides=[0,1].map(k=>{const sets=w.tests.map(t=>table[t.kind][Number(t.swap)!==k?1:0].get(t.id)).filter(s=>s!==undefined).sort((a,b)=>a.size-b.size);if(!sets.length)return null;
  return [...sets[0]].filter(p=>sets.every(s=>s.has(p))).map(key);});rows.push({word:w.word,sides});}
 const missing=rows.filter(r=>r.sides.some(q=>q===null)&&r.sides.every(q=>q===null||q.length));if(missing.length){const both=missing.filter(r=>r.sides[0]===null&&r.sides[1]===null).length;
  const exterior=[0,1].map(side=>{const by=new Map();for(const r of missing)if(r.sides[side]===null&&r.sides[1-side]!==null){for(const k of r.sides[1-side])by.set(k,(by.get(k)||0)+1);}return both+[...by.values()].reduce((m,x)=>Math.max(m,x),0);});
  return {missing:missing.length,unrestrictedBoth:both,exteriorMax:exterior,words:rows.length};}
 const cells=new Map();for(const [i,r] of rows.entries()){if(!r.sides[0]?.length||!r.sides[1]?.length)continue;for(const a of r.sides[0])for(const b of r.sides[1]){const k=a+','+b;if(!cells.has(k))cells.set(k,[]);cells.get(k).push(i);}}
 const strong=[...cells].filter(([k,ids])=>ids.length>=minimum).map(([k,ids])=>({pair:k.split(',').map(Number),ids}));
 return {words:rows.map(x=>x.word),polys:[...polyMap.keys()].map(p=>p.split(',')),allPairs:cells.size,maxWords:strong.reduce((n,r)=>Math.max(n,r.ids.length),0),strong};}
module.exports={inventory,tables,combine};
if(require.main===module){const out=combine(tables(process.argv[2]||'.'));if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(out));console.log(out.missing??0,Array.isArray(out.words)?out.words.length:out.words,out.allPairs,out.strong?.length);}
