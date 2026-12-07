"use strict";
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function solve(m,k,maxNodes=2000000){
  const budget=k-1;
  const rows=primes.map(p=>({p,steps:Array.from(new Set(Array.from({length:Math.floor(111/p)},(_,j)=>(j*p)%m)))}));
  if(k<2)return {m,k,nodes:0,complete:true};
  const lastSeed=primes.length-k;
  let nodes=0,branches=0,prunes=0;
  function key(a){
    let b=a.slice().sort((x,y)=>x-y),g=b.map((v,i)=>i+1<b.length?b[i+1]-v:m+b[0]-v),l=g.length,hi=Math.max(...g),best="";
    for(let i=0;i<l;i++)if(g[i]===hi){
      let f="",r="";for(let j=0;j<l;j++){f+=String.fromCharCode(g[(i+j)%l]);r+=String.fromCharCode(g[(i+l-j)%l]);}
      if(f>best)best=f;if(r>best)best=r;
    }
    return best;
  }
  let witness=null,stopped=false;
  for(let seed=0;seed<=lastSeed&&!witness&&!stopped;seed++){
    if(rows[seed].steps.length>budget)continue;
    const possible=rows.slice(seed).filter(r=>r.steps.length<=budget);
    if(possible.length<k)continue;
    const seen=new Set(), scratch=Array.from({length:k+1},()=>new Uint8Array(m));
    function visit(a,depth){
      let q=key(a);if(seen.has(q))return; seen.add(q);
      if(++nodes>maxNodes){stopped=true;return;}
      let have=0,possibleCount=0,starts=[],supported=[],avail=budget-a.length;
      const cnt=scratch[depth],inA=new Uint8Array(m);for(const y of a)inA[y]=1;
      for(let ri=0;ri<possible.length;ri++){
        let row=possible[ri],ds=row.steps,full=-1,can=ds.length<=avail,touched=[];
        for(const y of a)for(const d of ds){
          let u=y-d;if(u<0)u+=m;if(cnt[u]++===0)touched.push(u);
        }
        for(const u of touched){let extra=ds.length-cnt[u];cnt[u]=0;
          if(extra===0){full=u;can=true;}
          else if(extra<=avail){can=true;if(ri!==0)starts.push([row,u,extra]);}
        }
        if(full>=0){have++;supported.push([row.p,full]);}
        if(can)possibleCount++;
        if(possibleCount+possible.length-ri-1<k){prunes++;return;}
      }
      if(have>=k){witness={U:a.slice().sort((x,y)=>x-y),rows:supported.slice(0,k)};return;}
      if(avail===0)return;
      starts.sort((a,b)=>a[2]-b[2]);
      for(const [row,u] of starts){let b=a.slice();for(let d of row.steps){let y=u+d;if(y>=m)y-=m;if(!inA[y])b.push(y);}
        branches++;visit(b,depth+1);if(witness||stopped)return;
      }
    }
    visit(rows[seed].steps.slice(),0);
  }
  if(witness){let a=new Set(witness.U);if(a.size>=k||new Set(witness.rows.map(([p])=>p)).size!==k)throw Error("bad cardinality");for(const [p,s] of witness.rows)for(let j=0;j<Math.floor(111/p);j++)if(!a.has((s+j*p)%m))throw Error("bad incidence");}
  return {m,k,nodes,branches,prunes,witness,complete:!stopped};
}
function firstFailure(m) {
  const cases=[];
  for (let k=2;k<=primes.length;k++) {
    const result=solve(m,k);
    if (!result.complete) throw Error("Search budget exhausted for "+m+", "+k);
    cases.push(result);
    if (result.witness) break;
  }
  return {m,cases};
}
function compact(z){
  const last=z.cases[z.cases.length-1];
  return {m:z.m,passes:!last.witness,visited:z.cases.reduce((s,c)=>s+c.nodes,0),
    failure:last.witness?{k:last.k,...last.witness}:null,
    exhaustive:!last.witness?z.cases.map(c=>[c.k,c.nodes,c.branches||0,c.prunes||0]):null};
}
function report(all) {
  return {scale:111, primes, lowerModulus:all[0].m, upperModulus:all[all.length-1].m,
    records:all.map(compact)};
}
if (typeof process !== "undefined" && typeof module !== "undefined" && require.main===module){
  const [lo,hi]=process.argv.slice(2).map(Number);
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<1||hi<lo||hi>2000)throw Error("Use node cyclic_hall.js MIN MAX (1<=MIN<=MAX<=2000)");
  const out=[];for(let m=lo;m<=hi;m++)out.push(firstFailure(m));
  process.stdout.write(JSON.stringify(report(out))+"\n");
}
