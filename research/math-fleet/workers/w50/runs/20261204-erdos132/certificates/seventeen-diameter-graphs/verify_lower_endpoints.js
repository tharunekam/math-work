"use strict";
const {radial,ordinal,perimeter,testPrincipal,mixed,gram,branch,congruentFrames,circlePtolemyCheck}=require("./verify_twelve_strong.js");
function absoluteQuartets(constants){
 const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],eid=(a,b)=>edges.findIndex(v=>v[0]===Math.min(a,b)&&v[1]===Math.max(a,b)),perms=[];
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
   const p=[a,b,c,d];if(new Set(p).size===4)perms.push(edges.map(([i,j])=>eid(p[i],p[j])));
 }
 const shapes=new Map(),rows=new Map(),tests=constants.map(C=>Array.isArray(C)?perimeter(C[0],C[1]):perimeter(C));
 const bits=constants.map(()=>new Uint8Array(65536)),count=constants.map(()=>0);let before=0;
 function area(rank){
   const n=Math.max(...rank),get=(a,b)=>rank[eid(a,b)];
   const linear=(a,b,c)=>Array.from({length:n},(_,i)=>(+(a>i))+(b>i)-(c>i));
   function possible(p,q,r,s){for(let i=0;i<n;i++)for(let j=i;j<n;j++){
      const v=p[i]*q[j]-r[i]*s[j]+(i===j?0:p[j]*q[i]-r[j]*s[i]);if(v>0)return true;
     }return false;}
   for(let i=0;i<4;i++){
     const a=i,b=(i+1)%4,c=(i+2)%4,d=(i+3)%4,x=get(a,b),y=get(a,c),z=get(a,d);
     const A=linear(x,x,0),B=linear(y,y,0),C=linear(z,z,0);
     const U=linear(x,y,get(b,c)),V=linear(x,z,get(b,d)),W=linear(y,z,get(c,d));
     if(!possible(A,W,U,V)||!possible(U,W,B,V)||!possible(U,C,V,W))return false;
   }
   for(const [i,j] of [[0,5],[2,3]])if(Math.min(rank[1],rank[4])<=Math.min(rank[i],rank[j])&&Math.max(rank[1],rank[4])<=Math.max(rank[i],rank[j]))return false;
   return true;
 }
 for(let ix=0;ix<262144;ix++){
   const rank=edges.map((_,j)=>1+((ix>>(3*j))&7)),sorted=[...new Set(rank)].sort((a,b)=>a-b),typ=rank.map(x=>sorted.indexOf(x)+1),key=typ.join("");
   if(!shapes.has(key))shapes.set(key,area(typ));if(!shapes.get(key))continue;
   let canon=Infinity;for(const p of perms){let ci=0;for(const i of p)ci=8*ci+rank[i]-1;if(ci<canon)canon=ci;}
   if(!rows.has(canon)){const row=gram(rank);const lo=Math.min(...row),hi=Math.max(...row);
     rows.set(canon,lo===0&&hi===0||lo<0&&hi>0?tests.map(t=>!t(row)):null);}
   const res=rows.get(canon);if(!res)continue;before++;
   for(let j=0;j<res.length;j++)if(res[j]){count[j]++;bits[j][ix>>2]|=1<<(ix%4);}
 }
 if(before!==108388)throw Error("ordered quartet mismatch "+before);
 return constants.map((C,i)=>({C,count:count[i],bits:Array.from(bits[i],v=>v.toString(16)).join("")}));
}
function diameterOrbits(m){
  const pairs=[],id=Array.from({length:m},()=>Array(m));
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
  const end=pairs.map(([i,j])=>(1<<i)|(1<<j)),all=(1<<m)-1;
  const next=pairs.map(([a,b],i)=>new Set(pairs.map(([c,d],j)=>j>i&&((end[i]&end[j])||((a<c&&c<b)!==(a<d&&d<b)))?j:-1).filter(j=>j>=0)));
  const t=[];for(let k=0;k<m;k++)for(const s of [1,-1])t.push(pairs.map(([a,b])=>id[(k+s*a+m)%m][(k+s*b+m)%m]));
  const seen=new Set(),records=[];let count=0;
  const cover=g=>!g.length?0:1+Math.min(...pairs[g[0]].map(a=>cover(g.filter(i=>!pairs[i].includes(a)))));
  const lex=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0};
  function explore(g,v,available){
    if(v===all){count++;const key=g.join(",");if(!seen.has(key)){
      const orbit=t.map(p=>g.map(i=>p[i]).sort((a,b)=>a-b));for(const w of orbit)seen.add(w.join(","));
      const c=cover(g);if(c>=4&&c<=6)records.push({e:g.length,t:c,w:orbit.sort(lex)[0]});
    }}
    if(g.length===10||available.reduce((a,i)=>a|end[i],v)!==all)return;
    for(let j=0;j<available.length;j++){const i=available[j];explore([...g,i],v|end[i],available.slice(j+1).filter(k=>next[i].has(k)));}
  }
  explore([],0,pairs.map((_,i)=>i));return {count,records};
}
function lowerGrade(m,C,roots,bits,limit,circleCap=8,extra=null){
 const base=congruentFrames(ordinal(bits,96,radial),circleCap),pc=new Map(),cache=new Map(),primary=testPrincipal(perimeter(C));
 function prop(arg){const a=base(arg);if(!a.ok)return a;const why=extra?.(a.domains,a.circles)??circlePtolemyCheck(m,a.domains,a.circles,pc);return why?{ok:false,rule:why}:a;}
 const check=(m,d,c,g)=>mixed(m,d,c,primary,g),all=[];
 for(const g of roots){
   const a=prop({m,w:g.w});if(!a.ok){all.push({edges:g.w,closed:true,root:a.rule});continue}
   const why=check(m,a.domains,cache,gram);if(why){all.push({edges:g.w,closed:true,root:why});continue}
   const v=branch(m,{g,domains:a.domains},limit,prop,check,gram,cache);
   all.push({edges:g.w,...v});
 }
 return all;
}
const withoutFive=bits=>{let out='',count=0;for(let i=0;i<bits.length;i++){let n=parseInt(bits[i],16);for(let j=0;j<4;j++)if(n&(1<<j)){const q=4*i+j,s=new Set(Array.from({length:6},(_,h)=>(q>>(3*h))&7));if(s.size===5)n^=1<<j;else count++;}out+=n.toString(16);}return {count,bits:out}};
module.exports={absoluteQuartets,diameterOrbits,lowerGrade};
if(require.main===module){
const fs=require("node:fs");
const m=Number(process.argv[2]),argument=process.argv[3]||"65";
const factors={7:3,8:5,9:7,10:9,11:11,12:13,13:16},known={7:1,8:10,9:36,10:115,11:259,12:462,13:522};
if(!factors[m])throw Error("expected endpoint order 7 to 13");
const C=factors[m];if(!(m*m*49>(C+1)*484))throw Error("perimeter factor");
const [table]=absoluteQuartets([C]),{records}=diameterOrbits(m);
if(process.argv.includes("--no-five"))table.bits=withoutFive(table.bits).bits;
if(records.length!==known[m])throw Error("graph enumeration mismatch");
if(argument==="--receipt"){
  const file=process.argv[4];if(!file)throw Error("a receipt path is required");
  const saved=JSON.parse(fs.readFileSync(file,"utf8"));
  if(saved.m!==m)throw Error("endpoint order mismatch");
  const cap=saved.circleCap??saved.cap,limit=saved.limit??saved.nodesPerRoot;
  if(![6,7,8].includes(cap)||!Number.isInteger(limit)||limit<1)throw Error("invalid certificate parameters");
  const expected=saved.rows??[saved],byKey=new Map(records.map(g=>[g.w.join(","),g]));
  const roots=expected.map(v=>{const g=byKey.get(v.edges.join(","));if(!g)throw Error("unscheduled diameter graph");return g;});
  const extra=saved.rectangularSix?require("./six_circle_rectangular.js").sixCircleRectangularTest(m).test:saved.sixPalette?require("./six_circle_palette.js").sixCirclePaletteTest(m):null;
  const actual=lowerGrade(m,C,roots,table.bits,limit,cap,extra);
  actual.forEach((v,i)=>{for(const [key,value] of Object.entries(v)){
    if(JSON.stringify(value)!==JSON.stringify(expected[i][key]))throw Error("receipt mismatch: "+i+" "+key);
  }});
  console.log(JSON.stringify({m,C,cap,limit,verified:actual.length,closed:actual.filter(x=>x.closed).length}));
}else{
  const limit=Number(argument),cap=Number(process.argv[4]||8);
  if(!Number.isInteger(limit)||limit<1||![6,7,8].includes(cap))throw Error("positive node cap and circle cap 6, 7 or 8 required");
  const selection=process.argv.find(v=>v.startsWith("--orbits="));
  const selected=selection?selection.slice(9).split(",").map(v=>{if(!/^[0-9]+$/.test(v)||!records[Number(v)])throw Error("invalid orbit: "+v);return records[Number(v)];}):records;
  const extra=process.argv.includes("--rectangular-six")?require("./six_circle_rectangular.js").sixCircleRectangularTest(m).test:process.argv.includes("--six-palette")?require("./six_circle_palette.js").sixCirclePaletteTest(m):null;
  const rows=lowerGrade(m,C,selected,table.bits,limit,cap,extra);
  for(const row of rows)console.log(JSON.stringify(row));
  console.log(JSON.stringify({m,C,quartets:table.count,graphs:rows.length,closed:rows.filter(x=>x.closed).length}));
}
}
