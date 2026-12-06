"use strict";
const fs=require("node:fs"),path=require("node:path");
function verify(source) {
  const primes=new Uint8Array(24301).fill(1);primes[0]=primes[1]=0;
  for (let p=2;p*p<primes.length;p++) if(primes[p]) for(let n=p*p;n<primes.length;n+=p)primes[n]=0;
  const lists=new Map();
  for(const m of source.matchAll(/^def p(\d+) : List ℕ := (\[[^\]]*\])(?: \+\+ p(\d+))?$/gm)){
    const cut=+m[1],actual=JSON.parse(m[2]).concat(m[3]?lists.get(+m[3]):[]);
    const expect=[];for(let p=cut-1;p>=2;p--)if(primes[p])expect.push(p);
    if(!actual||actual.length!==expect.length||actual.some((p,i)=>p!==expect[i]))throw Error("Prime list "+cut);
    lists.set(cut,actual);
  }
  const rows=new Map();
  for(const m of source.matchAll(/^private def r(\d+) : List \(ℕ × ℕ\) := \[([^\n]*)\]$/gm))
    rows.set(+m[1],[...m[2].matchAll(/\((\d+),(\d+)\)/g)].map(v=>[+v[1],+v[2]]));
  const query=new Map(), endpoints=[];let checked=0,total=0,masks=0,used=0;
  for(const m of source.matchAll(/^private noncomputable def m(\d+) : PLift \(verify \(segTab (\d+) (\d+) p(\d+)\) (\d+) 0 (\d+) r(\d+) = true\)/gm)){
    const [i,A,S,cut,size,start,ri]=m.slice(1).map(Number);
    if(i!==masks||ri!==i||A!==used||S!==size||start!==total)throw Error("Bad adjacency at "+i);
    if(i && !(24301<=2*A+1 && 2*(A+S)<cut*cut))throw Error("Unjustified band "+cut);
    const survivors=new Uint8Array(S).fill(1);
    for(const p of lists.get(cut)){if(p===2)continue;const phase=(((p-1)/2-A%p)+p)%p;for(let j=phase;j<S;j+=p)survivors[j]=0;}
    let prev=0;const rr=rows.get(i);
    for(const [off,rank] of rr){if(off<=prev||off>S)throw Error("Nonmonotone local rows");for(let j=prev;j<off;j++)total+=survivors[j];if(total!==rank)throw Error("Wrong row "+[i,off,total,rank]);query.set(i+":"+off,[A+off,total]);prev=off;checked++;}
    if(prev!==S)throw Error("Missing block boundary");masks++;used+=S;endpoints.push({index:i,start:A,width:S,cut,rows:rr.length,endpoint_rank:total});
  }
  let verifiedQueries=0;const bySlope={18:[],19:[]};
  for(const m of source.matchAll(/^theorem q(18|19)_(\d+) : Nat.primeCounting' (\d+) = (\d+) := atRank \(off := (\d+)\) \(val := (\d+)\) b(\d+) /gm)){
    const [k,i,arg,rank,off,val,block]=m.slice(1).map(Number),p=query.get(block+":"+off);
    if(!p||Math.floor(arg/2)!==p[0]||val!==p[1]||rank!==val+2699||i!==bySlope[k].length+1)throw Error("Rank target mismatch "+m[0]);
    bySlope[k].push({arg,rank});verifiedQueries++;
  }
  const ends={};
  for(let k of [18,19]){
    const v=JSON.parse(source.match(new RegExp("^def values"+k+" : List ℕ := (\\[[^\\n]*?\\])$","m"))[1]);let a=1;
    if(v.length!==bySlope[k].length||v.length>850)throw Error("Trajectory length");
    for(let i=0;i<v.length;i++){const {arg,rank}=bySlope[k][i];if(arg!==k*(a+1322164)-20868473||v[i]!==Math.max(a,Math.min(1748116320732,rank+1))||v[i]<=a)throw Error("Original iteration "+k+":"+i);a=v[i];}ends[k]=a;
  }
  if(masks!==563||checked!==1027||verifiedQueries!==465||ends[18]!==13035617||ends[19]!==30841311)throw Error("Incomplete verification");
  return {prime_lists:lists.size,physical_masks:masks,odd_positions:used,prefix_ranks:checked,strict_prime_ranks:verifiedQueries,trajectory_lengths:{18:bySlope[18].length,19:bySlope[19].length},ends,blocks:endpoints};
}
const source=fs.readFileSync(path.join(__dirname,"proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.lean"),"utf8");
const result=verify(source);
console.log(JSON.stringify(result));
