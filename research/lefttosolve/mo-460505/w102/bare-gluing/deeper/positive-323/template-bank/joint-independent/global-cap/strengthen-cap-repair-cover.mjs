#!/usr/bin/env node
import {readFileSync} from 'node:fs';
function extendiblePacking(direct, translated, input, budgets) {
  const pack=input.best.selected, sample=direct.sample_record, fullMask=(1n<<36n)-1n;
  const A=Array.from({length:81},(_,u)=>Array.from({length:81},(_,v)=>{let r=0;for(let p=1;p<81;p*=3)r+=((Math.floor(u/p)+Math.floor(v/p))%3)*p;return r;}));
  const add=(u,v)=>81*A[Math.floor(u/81)][Math.floor(v/81)]+A[u%81][v%81];
  const neg=Array.from({length:2187},(_,i)=>add(i,i)), pg=u=>Math.min(u,neg[u]),sub=(u,v)=>add(u,neg[v]);
  const dirs=Array.from({length:2186},(_,i)=>i+1).filter(u=>pg(u)===u);
  const members=(u,v)=>[u,v,pg(add(u,v)),pg(sub(u,v))];
  const sourceSum=(i)=>{const p=sample.specification[i].map((j,k)=>[...sample.rows[j],(sample.phases[j]+(k===2?1:0))%3].reduce((m,x)=>3*m+x,0));return [add(p[0],add(p[1],p[2])), [pg(sub(p[0],p[1])),pg(sub(p[0],p[2])),pg(sub(p[1],p[2]))]];};
  const fixed=new Set([...direct.excluded_short_directions,...translated.additional_forbidden_shorts,1446,123,409,1123,443,326,1058]);
  if(fixed.size!==132)throw Error('Expected 132 proved nonshort directions');
  const N=new Map(), shorts=new Map();let total=0;
  for (const r of pack){
    const i=r.orbit, bit=1n<<BigInt(i),[s,g]=sourceSum(i),h=pg(s),a=r.a,v=r.v;
    for(const u of [...g,h])fixed.add(u);
    const H=new Set([a,h,...g]);
    for(const p of [...g,h])for(const u of members(a,p))H.add(u);
    const occupied=new Set([...g,...members(a,h).filter(u=>u!==a),...members(a,v).filter(u=>u!==v)]);
    if(occupied.size!==9||H.size!==13)throw Error('Wrong local plane');
    for(const x of H){const map=occupied.has(x)?N:shorts;map.set(x,(map.get(x)??0n)|bit);}
    total++;
  }
  if(total!==36)throw Error('Need complete pack');
  const tri=input.best.all_collinear_short_triples;
  for(const [x,y,z] of tri)if(!members(x,y).includes(z))throw Error('Invalid old cap obstruction');
  const clauses=tri.map(t=>t.filter(u=>u!==1).map(u=>shorts.get(u)));
  function cardinal(M){let c=0;while(M){M&=M-1n;c++;}return c;}
  const upperCache=new Map();
  function certify(T) {
    if(upperCache.has(T))return upperCache.get(T);
    const live=fullMask^T;
    const S=new Set([1,...[...shorts].filter(([u,b])=>Boolean(b&live)).map(([u])=>u)]);
    const deny=new Set(fixed);
    for(const [u,b]of N)if(b&live)deny.add(u);
    const sx=[...S].sort((a,b)=>a-b);
    for(let i=0;i<sx.length;i++)for(let j=i+1;j<sx.length;j++){
      const x=sx[i],y=sx[j],a=pg(add(x,y)),b=pg(sub(x,y));
      if(S.has(a)||S.has(b))throw Error('Unbroken cap triple at terminal node');
      deny.add(a);deny.add(b);
    }
    const free=dirs.filter(d=>!S.has(d)&&!deny.has(d));
    const freeSet=new Set(free),neighbors=new Map();
    for(const x of free){const nb=new Set();for(const q of sx)for(const y of [pg(add(x,q)),pg(sub(x,q))])if(freeSet.has(y))nb.add(y);
      neighbors.set(x,nb);}
    let capUpper=sx.length+free.length;
    const left=new Set(free);let classes=0;
    while(left.size) {
      let first=-1,max=-1;
      for(const x of left){let n=0;for(const y of neighbors.get(x))if(left.has(y))n++;
        if(n>max){max=n;first=x;}}
      left.delete(first);let poss=[...neighbors.get(first)].filter(x=>left.has(x));
      while(poss.length){let ybest=-1,m=-1;
        for(const y of poss){let n=0;for(const z of poss)if(neighbors.get(y).has(z))n++;if(n>m){m=n;ybest=y;}}
        left.delete(ybest);poss=poss.filter(z=>neighbors.get(ybest).has(z));}
      classes++;
    }
    capUpper=sx.length+classes;
    if(capUpper>=112) {
      let state=123456789;
      const rnd=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
      const intersectCount=(xs,ys)=>{let n=0;for(const x of xs)if(ys.has(x))n++;return n;};
      for(let trial=0;trial<12 && capUpper>=112;trial++){
        const remaining=new Set(free);let cover=[];
        while(remaining.size) {
          let root=null,high=-1e9;
          for(const x of remaining) {
            const d=intersectCount(neighbors.get(x),remaining);
            const score=(trial%4===0?d:-d)+rnd()*(trial%3===0?6:2);
            if(score>high){high=score;root=x;}
          }
          remaining.delete(root);let block=[root];
          let pool=[...neighbors.get(root)].filter(x=>remaining.has(x));
          while(pool.length) {
            let best=-1,score=-1e9;
            for(const x of pool) {
              const s=pool.reduce((n,y)=>n+Number(neighbors.get(x).has(y)),0)
                 -.03*intersectCount(neighbors.get(x),remaining)+rnd()*.8;
              if(s>score){score=s;best=x;}
            }
            block.push(best);remaining.delete(best);pool=pool.filter(y=>neighbors.get(best).has(y));
          }
          cover.push(block);
        }
        // Delete a colour class whose vertices can all move into existing
        // classes. Each insertion preserves the explicit pairwise certificate.
        cover.sort((a,b)=>b.length-a.length);
        for(let i=cover.length-1;i>=0;i--) {
          const group=cover[i];if(group.length>4)continue;
          const targets=[];
          function move(j) {
            if(j===group.length)return true;
            const x=group[j];
            for(let t=0;t<cover.length;t++) if(t!==i&&cover[t].every(y=>neighbors.get(x).has(y))){
              cover[t].push(x);targets.push(t);
              if(move(j+1))return true;
              targets.pop();cover[t].pop();
            }
            return false;
          }
          if(move(0))cover.splice(i,1);
        }
        if(cover.flat().length!==free.length || new Set(cover.flat()).size!==free.length ||
           !cover.every(c=>c.every((x,i)=>c.slice(0,i).every(y=>neighbors.get(x).has(y)))))
          throw Error('Invalid strengthened clique cover');
        capUpper=Math.min(capUpper,sx.length+cover.length);
      }
    }
    classes=capUpper-sx.length;
    const result={upper:capUpper,shorts:sx.length,eligible:free.length,groups:classes};
    upperCache.set(T,result);return result;
  }
  const totals=[];
  for(const budget of budgets){
    let visited=new Set(), leaves=0,survivor=null, highest=-1,top=null;
    const hist={};
    function visit(T){
      const weight=cardinal(T);
      if(weight>budget||visited.has(T))return false;
      visited.add(T);
      const pending=clauses.filter(c=>!c.some(M=>(M&T)===M));
      if(!pending.length){
        leaves++;const cert=certify(T);hist[cert.upper]=(hist[cert.upper]||0)+1;
        if(cert.upper>highest){highest=cert.upper;top=T;}
        if(cert.upper>=112){survivor=T;return true;}
        if(weight===budget)return false;
        for(let i=0;i<36;i++)if(!(T&(1n<<BigInt(i)))&&visit(T|(1n<<BigInt(i))))return true;
        return false;
      }
      let best=null,quality=-1;
      for(const c of pending){
        const next=[...new Set(c.map(g=>g|T))].filter(q=>cardinal(q)<=budget);
        if(!next.length)return false;
        const score=100*(3-next.length)+Math.min(...next.map(cardinal));
        if(score>quality){quality=score;best=next;}
      }
      for(const child of best)if(visit(child))return true;
      return false;
    }
    const unresolved=visit(0n);
    const unpack=T=>T===null?null:Array.from({length:36},(_,i)=>i).filter(i=>T&(1n<<BigInt(i)));
    totals.push({removed_host_budget:budget,cap_upper_bound_at_least_112_found:unresolved,
      all_subsets_certifiably_incompatible_with_a_112_cap:!unresolved,distinct_search_states:visited.size,
      triple_free_terminals_examined:leaves,terminal_upper_bound_histogram:hist,largest_upper_bound:highest,
      sample_orbits_removed_at_largest_bound:unpack(top),first_unclassified_removal:unpack(survivor)});
  }
  return {sample:323,proof_inputs:{known_nonshort_commit:'8d6416dd294b89a3d8a3bc5eb55c02fe5816479e',complete_packing_commit:'f1684701a7fc17a0a5cf431febfb84e9411184fa'},
    budgets:totals,interpretation:'A retained group of native placements prescribes a cap subset. Each clique of eligible future directions can contribute at most one member, since every pair in that clique is collinear with an already prescribed short.',ambient_completion_proved:false};
}
const [directPath,translatedPath,packingPath,...budgets]=process.argv.slice(2);
const read = path => JSON.parse(readFileSync(path,'utf8'));
console.log(JSON.stringify(extendiblePacking(read(directPath),read(translatedPath),read(packingPath),budgets.map(Number))));
