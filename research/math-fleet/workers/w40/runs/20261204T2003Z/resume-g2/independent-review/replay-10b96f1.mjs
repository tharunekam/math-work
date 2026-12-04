// Independent executable review of the direct-data candidate, pinned at
// 10b96f13faef11d67348fa9f76a63c988315b3f1, blob 223e074f86d7140d7a10b442c977a645bc4cf054.
// Run: node replay-10b96f1.mjs path/to/direct-data/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
// Independent BigInt computation, NOT a Lean kernel receipt or publisher handoff.
// Core replay and row-validation logic executed in the independent JS review;
// Node file/crypto wrapper is provided for reproducibility.
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const source=readFileSync(process.argv[2]);
const sha=createHash("sha256").update(source).digest("hex");
if(sha!=="716c8b124fe01adb825c2931945aca38217d39634c2c8c21f8b87d6bade833a4") throw Error("wrong source");
const s=source.toString("utf8");
const check=(b,m)=>{if(!b)throw Error(m)};
const ft=s.match(/def forwardTable : Array Nat := #\[([\s\S]*?)\]/)[1].match(/\d+/g).map(Number);
const inv=new Map(ft.map((v,i)=>[v,i]));check(ft.length===1040&&inv.size===1040,"forward table");
function table(name,width){const blocks=[...s.matchAll(new RegExp("private def "+name+"p(\\d+) : Array Nat := #\\[([^\\]]*)\\]","g"))].sort((a,b)=>+a[1]-+b[1]).flatMap(m=>m[2].match(/0x[0-9a-f]+/g).map(BigInt));return Array.from({length:14536},(_,i)=>Number((blocks[Math.floor(i/12)]>>BigInt(width*(i%12)))&((1n<<BigInt(width))-1n)));}
const wires=table("wires",48),cases=table("cases",4),db=Array.from({length:4},()=>[]),tags=Array(10).fill(0);
const coord=w=>ft[(w>>1)-1],lo=x=>x&15,mid=x=>(x>>4)&15,hi=x=>(x>>8)&15;
const t=(a,b,c)=>a*256+b*16+c,aux=(k,a,b)=>4096+k*256+a*16+b,lit=(a,b)=>2*(inv.get(a)+1)+b;
let checked=0;
for(let i=0;i<wires.length;i++){
 const raw=Array.from({length:4},(_,j)=>Math.floor(wires[i]/2**(12*j))%4096);const [u,v,w,z]=raw;
 const I=coord(u),a=hi(I),b=mid(I),c=lo(I),sg=u&1,J=coord(v),K=coord(w),d=lo(J);let g,atoms,pts;
 if(!v){g=9;atoms=[[I,sg]];pts=[a,b,c];}
 else if(I>=4096){g=a===3?7:8;atoms=g===7?[[aux(3,b,c),0],[aux(2,b,c),0]]:[[aux(1,b,c),0],[aux(4,b,c),0]];pts=[b,c];}
 else if(!w){g=3;atoms=[[t(a,b,c),0],[aux(1,a,c),1]];pts=[a,b,c];}
 else if(z){let T=coord(z),e=lo(K),f=lo(T);if(T>=4096){g=6;atoms=[[t(a,b,c),1],[t(b,c,d),1],[t(c,d,e),1],[aux(4,a,e),1]];pts=[a,b,c,d,e];}else{g=2;atoms=[[t(a,b,c),1],[t(b,c,d),1],[t(c,d,e),1],[t(d,e,f),1]];pts=[a,b,c,d,e,f];}}
 else if(K>=4096){g=4+sg;atoms=[[t(a,b,c),sg],[t(b,c,d),sg],[aux(sg?2:3,a,d),1]];pts=[a,b,c,d];}
 else if((v&1)===sg){g=1;const e=lo(K);atoms=[[t(a,b,c),0],[t(b,c,d),0],[t(c,d,e),0]];pts=[a,b,c,d,e];}
 else{g=0;const slot=hi(K)===a?0:mid(J)===b?1:c===d?3:2;const cc=slot===3?mid(J):c,bit=v&1;const list=[t(a,b,cc),t(a,b,d),t(a,cc,d),t(b,cc,d)];const ix=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]][slot];atoms=ix.map((j,k)=>[list[j],k===1?bit:1-bit]);pts=[a,b,cc,d];}
 tags[g]++;check(cases[i]>0,"no case");
 for(let k=0;k<4;k++)if(cases[i]&(1<<k)){
  let ok=g===9?[[t(6,7,8),0],[t(7,8,9),0],[t(5,6,7),1],[t(8,9,10),1],[t(12,13,14),k<2?1:0],[k<2?t(10,11,12):t(6,9,11),k%2===0?1:0]].some(([x,y])=>x===I&&y===sg):pts.every((x,i)=>i===0||pts[i-1]<x);
  ok=ok&&atoms.every(([a,b])=>inv.has(a)&&raw.includes(lit(a,b)));check(ok,"invalid row "+i+" case "+k);db[k].push(raw.filter(Boolean).map(w=>w-2));checked++;
 }
}
const ts=s.slice(s.indexOf("namespace W40Literal"),s.indexOf("end W40Literal")),nodes=new Map([["z",{count:1}]]);
for(const m of ts.matchAll(/^def (\w+) : Tree := (.+)$/gm)){const toks=m[2].match(/\(|\)|\w+/g);let i=0;function parse(){const v=toks[i++];if(v==="("){const n=parse();check(toks[i++]===")","close");return n;}if(v==="s"){const k=Number(toks[i++]),yes=parse(),no=parse();return {k,yes,no,count:yes.count+no.count};}check(nodes.has(v),"unknown "+v);return nodes.get(v);}const n=parse();check(i===toks.length,"extra tokens");nodes.set(m[1],n);}
const results=[];
for(let k=0;k<4;k++){
 const root=nodes.get("h"+(k+1)),n=root.count,mask=(1n<<BigInt(n))-1n,seed=Array(2080).fill(0n);
 function fill(t,base){if(!t.yes)return;fill(t.yes,base);fill(t.no,base+t.yes.count);seed[2*t.k+1]|=((1n<<BigInt(t.yes.count))-1n)<<BigInt(base);seed[2*t.k]|=((1n<<BigInt(t.no.count))-1n)<<BigInt(base+t.yes.count);}fill(root,0);
 const rows=db[k],back=[...rows].reverse(),unitFirst=[...rows.filter(c=>c.length===1),...rows.filter(c=>c.length!==1)];
 for(const mode of ["canonical","active-mask","alternating","alternating-active","units-first-active"]){
  const b=[...seed];let firstAll=null,updates=0,visits=0,conf=0n,trace=[];
  for(let round=1;round<=25;round++){
   const live=mode.includes("active")?mask^conf:mask;
   const cs=mode.startsWith("alternating")&&round%2===0?back:mode==="units-first-active"?unitFirst:rows;
   for(const c of cs){visits++;const neg=c.map(x=>b[x^1]);for(let j=0;j<c.length;j++){let m=live;for(let l=0;l<c.length;l++)if(l!==j)m&=neg[l];const next=b[c[j]]|m;if(next!==b[c[j]]){b[c[j]]=next;updates++;}}}
   conf=0n;for(let j=0;j<1040;j++)conf|=b[2*j]&b[2*j+1];
   let count=0;for(const h of conf.toString(16))count+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(h,16)];trace.push(count);
   if(conf===mask){firstAll=round;break;}
  }
  results.push({case:k+1,mode,clauses:rows.length,leaves:n,rounds:firstAll,visits,updates,trace});
 }
}
console.log(JSON.stringify({sha,unionRows:wires.length,memberships:checked,invalid:0,tags,treeDefinitions:nodes.size-1,results},null,2));
/*
Observed independent JS execution on the exact connector-read source:
14536 rows, 33732 case memberships, 0 invalid, tags
[4154,2115,4147,270,835,799,2089,61,56,10], 487 tree definitions.
case | clauses | leaves | canonical rounds/updates | active-mask rounds/updates | units-first-active rounds/updates
1 | 8395 | 8734 | 22/335378 | 22/209747 | 22/203959
2 | 7731 | 6796 | 23/303892 | 23/184957 | 22/179430
3 | 9135 | 9488 | 21/356723 | 21/226211 | 20/220300
4 | 8471 | 8115 | 21/332078 | 21/209027 | 20/202272
Alternating forward/reverse failed to refute every leaf by round 25 in all four cases.
The active-mask change is logically conservative: visits only insert
deductions for a subset of rows, and the existing pass_good theorem
accepts an arbitrary row mask. Conflicts are monotone because every update
ORs bits into the board. An induction can reuse pass_good at each step
with the current conflict complement as the mask; no new trusted axiom
or unverified geometric shortcut is needed. For the current packed Nat
board, reduction in actual updates is not yet a measured Lean speedup.
Separate branch for review only: existing W40 lease remains untouched.
No official acceptance, Lean axiom audit of this optimization, or merge
is asserted. The original single-file checker was still running on
47443586345; no duplicate scheduled.
*/
