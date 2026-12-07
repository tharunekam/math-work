const {id,compose,inverse,isoms,factorTables}=require('./factorizations.cjs');
function tetrahedralFactorizations(type,emit=false) {
 const ar=n=>Array.from({length:n},(_,i)=>i), perm=a=>a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(p=>[x,...p])):[[]];
 const even=p=>p.reduce((s,x,i)=>s+p.slice(0,i).filter(y=>y>x).length,0)%2===0,G=perm([0,1,2,3]).filter(even);
 const gi=new Map(G.map((g,i)=>[g.join(),i])), product=(a,b)=>gi.get(G[b].map(v=>G[a][v]).join());
 const edges=[];for(let x=0;x<4;x++)for(let y=x+1;y<4;y++)edges.push([x,y]);
 const match4=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
 const syme=(x,y)=>String(Math.min(x,y))+String(Math.max(x,y)),tag=m=>m.map(e=>syme(...e)).sort().join();
 const operations=G.map((g,i)=>{let p=[],base=0;for(const size of type){
  let local;if(size===1)local=[0];if(size===3)local=match4.map(m=>match4.findIndex(n=>tag(n)===tag(m.map(e=>e.map(x=>g[x])))));
  if(size===4)local=g;if(size===6)local=edges.map(e=>edges.findIndex(r=>syme(...r)===syme(...e.map(x=>g[x]))));if(size===12)local=ar(12).map(j=>product(i,j));
  p.push(...local.map(x=>x+base));base+=size;
 }return p;});
 const enc=(a,b)=>14*Math.min(a,b)+Math.max(a,b),dec=e=>[Math.floor(e/14),e%14],ems=operations.map(p=>ar(196).map(e=>enc(...dec(e).map(v=>p[v]))));
 const orbit=new Int16Array(196).fill(-1),edgeCount=[];for(let x=0;x<14;x++)for(let y=0;y<x;y++){
  const e=enc(x,y);if(orbit[e]>=0)continue;const s=new Set(ems.map(p=>p[e]));for(const v of s)orbit[v]=edgeCount.length;edgeCount.push(s.size);
 }
 const support=new Map(),seen=new Set(),choices=[];let all=0,moving=0;
 function match(left,path){
  if(!left){all++;const k=path.join();if(seen.has(k))return;
   const by=new Map();for(const p of ems){let m=path.map(e=>p[e]).sort((a,b)=>a-b);by.set(m.join(),m);}
   for(const name of by.keys())seen.add(name);moving++;
   const points=[...by.values()].flat(),E=new Set(points);if(E.size!==points.length)return;
   let mask=0;for(const e of E)mask|=1<<orbit[e];
   const n=choices.length;choices.push({mask,members:[...by.values()]});if(!support.has(mask))support.set(mask,[]);support.get(mask).push(n);return;
  }
  const bit=left&-left,x=31-Math.clz32(bit);left^=bit;for(let v=left;v;v&=v-1){const b=v&-v,y=31-Math.clz32(b);
   path.push(enc(x,y));match(left^b,path);path.pop();}
 }
 match(16383,[]);if(all!==135135||seen.size!==all)throw Error('match orbits');
 const cov=ar(edgeCount.length).map((_,i)=>[...support.keys()].filter(s=>s>>i&1));
 const solutions=[],pattern=[],memo=new Map();
 function cover(left){
  if(!left){if(!emit)return 1;const sel=[];
   function expand(j){if(j===pattern.length){solutions.push(sel.flatMap(m=>choices[m].members).map(m=>m.map(dec)));return;}
    for(const v of support.get(pattern[j])){sel.push(v);expand(j+1);sel.pop();}}
   expand(0);return 1;
  }
  if(!emit&&memo.has(left))return memo.get(left);
  let seed=31-Math.clz32(left&-left),sum=0;
  for(const s of cov[seed])if((s&left)===s){pattern.push(s);sum+=support.get(s).length*cover(left^s);pattern.pop();}
  if(!emit)memo.set(left,sum);return sum;
 }
 const total=cover((1<<edgeCount.length)-1);
 return {type,edge_orbits:edgeCount,matching_orbits:moving,eligible:choices.length,supports:support.size,total,solutions};
}
function classifyRawTables(tables){
 const models=[];
 for(const [i,edges] of tables.entries()){
  const F=factorTables(edges),same=models.find(m=>isoms(F,m.table,true).length);
  if(same){same.inputs.push(i);continue;}
  const aut=isoms(F,F),seen=new Set(),classes=[];
  for(const p of aut){
   const p2=compose(p,p);
   if(p.join()===id.join()||compose(p,p2).join()!==id.join()||p.filter((v,x)=>v===x).length!==2||seen.has(p.join()))continue;
   const orbit=new Set();for(const h of aut){const ih=inverse(h);for(const t of [p,p2])orbit.add(compose(compose(h,t),ih).join());}
   for(const s of orbit)seen.add(s);classes.push({generator:p,subgroups:orbit.size/2});
  }
  models.push({inputs:[i],table:F,order:aut.length,classes});
 }return models;
}

const types=[[1,1,12],[1,1,6,6],[1,1,3,3,6],[1,4,3,6],[1,4,3,3,3],[4,4,6],[4,4,3,3]];
const runs=types.map(type=>tetrahedralFactorizations(type,true));
const models=classifyRawTables(runs.flatMap(r=>r.solutions));
console.log(JSON.stringify({types:runs.map(({solutions,...r})=>r),models:models.map(({table,...m})=>({...m,factors:table.factors}))}));
