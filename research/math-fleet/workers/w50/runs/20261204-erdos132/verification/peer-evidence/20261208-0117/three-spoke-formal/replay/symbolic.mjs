import {readFileSync} from 'node:fs';
import {profiles,values,prim,excludePos,mul,triangle} from './profile-arithmetic.mjs';

function loadSplits(source) {
  const split=new Map();
  let bucket;
  for(const line of source.split('\n')) {
    const h=line.match(/^\s*\|\s*(\d+)\s*=>/);
    if(h) bucket=Number(h[1]);
    for(const m of line.matchAll(/\((\[[\s\d,-]*\]),(\[[\s\d,-]*\]),(\[[\s\d,-]*\])\)/g)) {
      const [p,a,b]=m.slice(1).map(JSON.parse);
      if(bucket!==Math.abs(p[0])%31 || split.has(String(p)) || !a.length || !b.length ||
        String(prim(mul(a,b)))!==String(p)) throw Error('invalid split row '+p);
      split.set(String(p),[a,b]);
    }
  }
  if(split.size!==678) throw Error('incomplete split table');
  return split;
}
const dictionary=loadSplits(readFileSync(new URL('../ThreeSpokeSplitTable.lean',import.meta.url),'utf8')), used=new Set(), memo=new Map();
let maxSteps=0,maxDepth=0;
function possible(f,q) {
  const key=String(prim(f))+'|'+String(prim(q));
  if(memo.has(key)) return memo.get(key);
  let a=f.map(BigInt),b=q.map(BigInt),answer=true,steps=0;
  for(;steps<24;steps++) {
    if(a.length===1||b.length===1) {answer=false;break;}
    if(!a.length||!b.length) break;
    if(a.length<b.length) {[a,b]=[b,a];continue;}
    const shift=a.length-b.length,p=a.at(-1),s=b.at(-1);
    a=a.map((v,i)=>v*s-(i<shift?0n:p*b[i-shift]));
    while(a.length && a.at(-1)===0n) a.pop();
  }
  if(steps===24) throw Error('exhausted pseudo-remainder fuel');
  maxSteps=Math.max(maxSteps,steps);memo.set(key,answer);
  return answer;
}
const rows=Array.from({length:27},(_,k)=>k),targets=new Set(['-2,1','-3,1','-3,2','-4,1','6,-6,1']);
function checkShape(shape) {
  const model=values(profiles(...shape)),r={shape,cases:0,zeroDen:0,seeds:0,sign:0,screen:0,residue:0,splits:0};
  for(const i of rows) for(let j=0;j<i;j++) for(const a of [1,3]) {
    const bank=model.bank(i,j,a);r.cases++;
    if(!bank.e.length) {r.zeroDen++;continue;}
    const pairs=new Map();
    function pair(p,q) {
      const k=27*p+q;
      if(!pairs.has(k)) pairs.set(k,bank.label(p,q));
      return pairs.get(k);
    }
    function screen(test) {
      const pool=rows.filter(k=>test(bank.hit[k]));
      if(!pool.includes(i)||!pool.includes(j)) return false;
      const edge=(u,v)=>pair(u,v).some(test),cross=(u,v)=>pair(u,v).slice(2).some(test);
      const common=pool.filter(k=>k!==i&&k!==j&&edge(i,k)&&edge(j,k));
      return common.length>=4&&triangle(common,edge)&&triangle(pool,cross);
    }
    if(screen(p=>!p.length)) throw Error('generic solution');
    const generic=rows.filter(k=>!bank.hit[k].length),seeds=new Map();
    function addSeed(p) {if(p.length){const f=prim(p);seeds.set(String(f),f);}}
    bank.hit.forEach(addSeed);
    for(const p of generic) for(const q of generic) pair(p,q).forEach(addSeed);
    const seen=new Set();r.seeds+=seeds.size;
    function rootPass(f,fuel) {
      maxDepth=Math.max(maxDepth,6-fuel);
      if(!fuel) throw Error('exhausted split fuel');
      const key=String(f),m=key+';'+fuel;
      if(seen.has(m)) return;
      seen.add(m);
      if(excludePos(f)) {r.sign++;return;}
      if(!screen(q=>possible(f,q))) {r.screen++;return;}
      if(targets.has(key)) {r.residue++;return;}
      const split=dictionary.get(key);
      if(!split) throw Error('missing factor certificate '+key);
      used.add(key);r.splits++;
      for(const child of split) rootPass(child,fuel-1);
    }
    for(const f of seeds.values()) rootPass(f,6);
  }
  return r;
}
const shapes=[[1,1,1],[1,1,3],[3,3,1]].map(checkShape);
console.log(JSON.stringify({dictionary:dictionary.size,used:used.size,shapes,distinctRootComparisons:memo.size,maxPseudoSteps:maxSteps,maxSplitDepth:maxDepth},null,2));