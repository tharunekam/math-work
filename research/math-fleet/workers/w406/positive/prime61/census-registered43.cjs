"use strict";

// Use exact integer arithmetic for universal price and Mersenne constraints of W114's original local rule.
const MERSENNE = [2,3,5,7,13,17,19,31].map(k => ({k,q:2**k-1}));
const EXCLUDED = new Set([23,137,547]);
const UNIT = 1n<<80n;
const ROOT43 = {level:46,b:43,c:2,D:16777216n,X:[13,19,31,43]};
const ROOT383 = {level:41,b:383,c:0,D:70368744177664n,X:[13,43,47,61,127,151,383]};

const {primality}=require("./census-forced383.cjs");

function primeTable(limit) {
  const prime=primality(Math.max(limit,MERSENNE.at(-1).q));
  for(const m of MERSENNE)if(!prime(m.q)||EXCLUDED.has(m.q))throw Error("Mersenne certificate");
  return prime;
}

function force(st,limit,prime) {
  const B=2n*3n**BigInt(st.c+1)*st.X.reduce((v,f)=>v*BigInt(f),1n),g=B-st.D;
  if(g<=0n)return {terminal:true};
  const n=st.X.length,size=1<<(n+st.c);
  if(n+st.c>18)throw Error("Finite resource set too wide");
  const rows=[];
  for(let mask=0;mask<(1<<n);++mask) {
    const p=st.X.reduce((v,f,i)=>mask&(1<<i)?v*BigInt(f):v,1n);
    for(let j=0;j<=st.c;++j) {
      const product=p*3n**BigInt(j);
      for(let k=1;(product<<BigInt(k))<=BigInt(limit+1);++k) {
        const q=Number((product<<BigInt(k))-1n);
        if(prime(q))rows.push({q,k,j,mask});
      }
    }
  }
  rows.sort((a,b)=>b.q-a.q);
  const lower=Array(size).fill(-1n),chosen=Array(size).fill(null);
  lower[0]=0n;
  let best=0,cutoff=0,capE=null,certificate=[];
  for(const row of rows) {
    if(row.mask||row.j) {
      const charge=2n*UNIT/BigInt(row.q-1);
      for(let bits=0;bits<(1<<st.c);++bits) {
        if(bits.toString(2).split("1").length-1!==row.j)continue;
        const use=row.mask|(bits<<n);
        for(let m=size-1;m>=0;--m) {
          if((m&use)||lower[m]<0n)continue;
          const next=m|use,v=lower[m]+charge;
          if(v>lower[next]) {
            lower[next]=v;chosen[next]={row,previous:chosen[m]};
            if(v>lower[best])best=next;
          }
        }
      }
    }
    // If z<=row.q, the first unexcluded Mersenne prime at or above row.q
    // cannot have exponent strictly smaller than e.
    const M=MERSENNE.find(x=>x.q>=row.q);
    const exponentFloor=8n*UNIT/(3n*(BigInt(M.q)-1n));
    if((lower[best]+exponentFloor)*B>=g*UNIT) {
      cutoff=row.q;capE=M;
      for(let node=chosen[best];node;node=node.previous)certificate.push(node.row);
      break;
    }
  }
  if(cutoff) {
    let num=8n,den=3n*(BigInt(capE.q)-1n),used=0,threes=0;
    for(const {q,k,j,mask} of certificate) {
      if(q<cutoff||q>limit||!prime(q)||(!mask&&!j)||(used&mask))throw Error("Invalid charge");
      const product=st.X.reduce((v,f,i)=>mask&(1<<i)?v*BigInt(f):v,1n);
      if((product*3n**BigInt(j)<<BigInt(k))-1n!==BigInt(q))throw Error("Candidate mismatch");
      used|=mask;threes+=j;const d=BigInt(q-1);num=num*d+2n*den;den*=d;
    }
    if(threes>st.c||capE.q<cutoff||num*B<g*den)throw Error("Insufficient exact lower certificate");
  }
  return {cutoff,capE,certificate,
    edges:rows.filter(t=>st.b<t.q&&t.q<=cutoff&&!EXCLUDED.has(t.q)).sort((a,b)=>a.q-b.q)};
}

function census(root,limit,observe) {
  if(!Number.isSafeInteger(limit)||limit<2||limit>1e9)throw Error("Unsupported finite prime horizon");
  const prime=primeTable(limit),pending=[{...root,first:"root"}],seen=new Set(),byFirst={},byThrees={},byLevel={};
  let edges=0,terminal=0,unresolvedLeaves=0,maxPrime=0,rootCertificate;
  while(pending.length) {
    const state=pending.pop(),key=[state.level,state.b,state.c,state.D,state.X.join(",")].join("|");
    if(seen.has(key))continue;seen.add(key); if(observe)observe(state,key);
    byFirst[state.first]=(byFirst[state.first]||0)+1;
    byThrees[state.c]=(byThrees[state.c]||0)+1;
    byLevel[state.level]=(byLevel[state.level]||0)+1;
    const facts=force(state,limit,prime);
    if(state.first==="root")rootCertificate=facts;
    if(facts.terminal){++terminal;continue;}
    if(!facts.edges.length)++unresolvedLeaves;
    for(const t of facts.edges) {
      if(state.level<=0||state.X.includes(t.q))throw Error("Invalid forced child");
      ++edges;maxPrime=Math.max(maxPrime,t.q);
      pending.push({level:state.level-1,b:t.q,c:state.c-t.j,D:state.D<<BigInt(t.k),
        X:state.X.filter((_,i)=>!(t.mask&(1<<i))).concat(t.q).sort((a,b)=>a-b),
        first:state.first==="root"?String(t.q):state.first});
    }
  }
  return {scope:"Necessary distinct local states for every witness; no historical rows or prices used",
    root:{...root,D:root.D.toString()},limit,states:seen.size,edges,terminal,unresolvedLeaves,maxPrime,
    byFirst,byThrees,byLevel,rootCertificate};
}

module.exports={ROOT43,ROOT383,census,force,primeTable};
if(require.main===module) {
  const root=process.argv[2]==="383"?ROOT383:ROOT43;
  console.log(JSON.stringify(census(root,Number(process.argv[3]||1000000000)),null,2));
}
