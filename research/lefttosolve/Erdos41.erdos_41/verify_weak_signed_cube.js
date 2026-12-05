"use strict";
// node verify_weak_prefix_extraction.js [universe-size, default 18]
function insist(ok, message) { if (!ok) throw Error(message); }
function append(map, key, val) {
  const v = map.get(key);
  if (v === undefined) map.set(key, [val]); else v.push(val);
}
function pairs(A) {
  const sums = new Map(), gaps = new Map();
  for (let j = 0; j < A.length; ++j) for (let i = 0; i < j; ++i) {
    const a = A[i], b = A[j];
    append(sums, a + b, [a,b]);
    append(gaps, b - a, [a,b]);
  }
  return {sums,gaps};
}
function sidon(A) {
  const vals = new Set();
  for (let j = 0; j < A.length; ++j) for (let i = 0; i <= j; ++i) {
    const s = A[i]+A[j];
    if (vals.has(s)) return false;
    vals.add(s);
  }
  return true;
}
function proper(A, weak) {
  const vals = new Map();
  for (let k = 0; k < A.length; ++k) for (let j = 0; j < k; ++j) for (let i = 0; i < j; ++i) {
    const s = A[i]+A[j]+A[k], old = vals.get(s);
    if (old && !weak) return false;
    if (old && old.some(([x,y,z]) => [x,y,z].every(t => t!==i && t!==j && t!==k))) return false;
    append(vals,s,[i,j,k]);
  }
  return true;
}
function signedStats(A) {
  const signed = new Map();
  for (const b of A) for (let j = 0; j < A.length; ++j) for (let i = 0; i < j; ++i) {
    if (A[i]!==b && A[j]!==b) append(signed,b-A[i]-A[j],[b,A[i],A[j]]);
  }
  let peak=0, collisions=0, excess=0;
  for(const fibre of signed.values()) {
    peak = Math.max(peak,fibre.length);
    collisions += fibre.length*(fibre.length-1)/2;
    excess += fibre.length-1;
  }
  insist(peak<=3 && excess<=collisions && 2*collisions<=7*A.length*(A.length-1),"signed fibre");
  return {peak,collisions,excess};
}
function matchData(A) {
  const {sums,gaps}=pairs(A), mate=new Map(), richS=new Set(),richH=new Set();
  function arm([x,y]) {
    insist((!mate.has(x)||mate.get(x)===y)&&(!mate.has(y)||mate.get(y)===x),"arm matching");
    mate.set(x,y);mate.set(y,x);
  }
  for(const [s,L] of sums) if (L.length>=5) {richS.add(s);L.forEach(arm);}
  for(const [h,L] of gaps) if (L.length>=16) {richH.add(h);L.forEach(arm);}
  return {mate,richS,richH};
}
function check(A) {
  const {mate,richS,richH}=matchData(A), fibres=new Map();
  function id(x){return mate.has(x)&&mate.get(x)<x?mate.get(x):x;}
  function abs(x){return x<0?-x:x;}
  for(const b of A) for (let j=0;j<A.length;++j) for(let i=0;i<j;++i) {
    const c=A[i],e=A[j]; if(b===c||b===e) continue;
    const bad=new Set([id(b),id(c),id(e)]).size<3;
    append(fibres,b-c-e,{b,c,e,internal:bad,mark:false});
  }
  let peak=0,goodPeak=0,three=0,internals=0,exceptional=0;
  for(const rows of fibres.values()) {
    peak=Math.max(peak,rows.length);
    for(let j=0;j<rows.length;++j) for(let i=0;i<j;++i) {
      const r=rows[i],t=rows[j];if(r.internal||t.internal) continue;
      const p=[r.b,t.c,t.e],q=[t.b,r.c,r.e];
      if(new Set(p).size!==3||new Set(q).size!==3) {r.mark=t.mark=true;continue;}
      const common=p.filter(x=>q.includes(x));
      insist(common.length===1,"missing proper common coordinate");
      const l=p.filter(x=>x!==common[0]),h=q.filter(x=>x!==common[0]);
      const canonical=richS.has(l[0]+l[1]) || l.some(x=>h.some(y=>richH.has(abs(x-y))));
      if(!canonical) r.mark=t.mark=true;
    }
    const good=rows.filter(r=>!r.internal&&!r.mark), signs=new Map(), ids=new Set();
    for(const r of good){
      ids.add([id(r.b),id(r.c),id(r.e)].sort((x,y)=>x<y?-1:x>y?1:0).join(","));
      for(const [x,s] of [[r.b,1],[r.c,-1],[r.e,-1]]){
        insist(!signs.has(x)||signs.get(x)===s,"variable sign");
        signs.set(x,s);
      }
    }
    insist(ids.size<=1&&good.length<=3,"signed cube");
    if(good.length===3) ++three;
    goodPeak=Math.max(goodPeak,good.length);
    internals+=rows.filter(r=>r.internal).length;
    exceptional+=rows.filter(r=>!r.internal&&r.mark).length;
  }
  return {n:A.length,peak,goodPeak,three,internals,exceptional};
}
function run(universe) {
  insist(Number.isSafeInteger(universe)&&universe>=0&&universe<=30,"universe");
  let checked=0,largest=0,rawPeak=0,totalExceptional=0;
  function visit(A,next){
    ++checked; const s=check(A); largest=Math.max(largest,A.length);rawPeak=Math.max(rawPeak,s.peak);
    totalExceptional+=s.exceptional+s.internals;
    for(let t=next;t<universe;++t){const B=[...A,t];if(proper(B,true))visit(B,t+1);}
  }
  visit([],0);
  const twins=[], symmetric=[], middle=10n**20n;
  for(let i=1;i<=16;++i){
    const u=10n**BigInt(i);twins.push(4n*u,4n*u+1n);symmetric.push(middle-u,middle+u);
  }
  symmetric.sort((x,y)=>x<y?-1:x>y?1:0);
  insist(proper(twins,true)&&proper(symmetric,true),"large example weakness");
  const translated=check(twins), bilateral=check(symmetric);
  insist(translated.goodPeak===3&&translated.three>=16*15*14/2,"sharp baseline");
  return {universe,checked,largest,rawPeak,totalExceptional,translated,bilateral};
}
if(typeof module!=="undefined"&&require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]||18))));
