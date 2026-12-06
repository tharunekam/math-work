"use strict";

const {signRows, product} = require("./frozen-raw-search");

// Local windows extend at most 23 steps ahead, so their sign weights use
// only the required common coefficients of other factors. Reuse those tables across
// the family. Full future correction columns are updated on demand.
function prepareAffine(reference, B, N) {
  if (!Number.isInteger(B) || !Number.isInteger(N) || B < 1 ||
      N <= B || N >= 2*(B+1) || N > 200) throw Error("unsupported affine horizon");
  const shared = N - B - 1;
  const filterPrefix = Math.min(shared, 29);
  let lastSignature = null, cofactor;
  function signature(words, degree) {
    return words.map((w,i) => w.slice(0,Math.floor(degree/(i+1)))).join("/");
  }
  const active = Array.from({length:N+1}, (_,n) =>
    Array.from({length:9},(_,k)=>k).filter(k => n % (k+1) === 0));
  const parity = new Uint8Array(N+1);
  parity[0] = 1;
  for (let k=1; k<=9; ++k)
    for (let n=k; n<=N; ++n) parity[n] ^= parity[n-k];

  const choices = Array(N+1);
  const feasibleByCoefficient = Array(N+1);
  const mass = Array.from({length:N+2}, () => new Int32Array(N+1));
  function configure(words) {
    const key = signature(words,shared);
    if (key === lastSignature) return;
    lastSignature = key;
    const basis = signRows(words,B);
    cofactor = basis.map((_,i) => product(basis,shared,i));
    for (let d=N; d>B; --d) {
      for (let n=d; n<=N; ++n) {
        mass[d][n] = mass[d+1][n];
        for (const k of active[d]) mass[d][n] += Math.abs(cofactor[k][n-d]);
      }
      choices[d] = [];
      for (let mask=0; mask<2**active[d].length; ++mask) {
        const delta = new Int32Array(N-d+1);
        for (const [i,k] of active[d].entries()) {
          const sign = (mask>>i)&1 ? -1 : 1;
          for (let n=d; n<=N; ++n) delta[n-d] += sign*cofactor[k][n-d];
        }
        choices[d].push({mask,delta});
      }
      const offset=active[d].length+1;
      feasibleByCoefficient[d]=Array.from({length:2*offset+1},(_,i)=>
        choices[d].filter(choice=>Math.abs(i-offset+choice.delta[0])<=parity[d]));
    }
  }
  configure(reference);

  // For each chosen pair/triple of future coefficients, their signed sum must
  // lie within the sum of the output allowances and the absolute contributions
  // of the remaining raw signs. The score changes only which valid cuts we test.
  function linearCuts(d) {
    const variables = [];
    for (let e=d+1; e<=N; ++e)
      for (const k of active[e]) variables.push({e,k});
    const length = Math.min(N-d,19), result = [];
    for (let j=1; j<length; ++j) for (let i=0; i<j; ++i) for (const s of [-1,1]) {
      const x=d+1+i, y=d+1+j;
      const pair = variables.map(({e,k}) =>
        (e<=x ? cofactor[k][x-e] : 0) + s*(e<=y ? cofactor[k][y-e] : 0));
      const bound = parity[x]+parity[y]+pair.reduce((a,v)=>a+Math.abs(v),0);
      const separate = parity[x]+parity[y]+mass[d+1][x]+mass[d+1][y];
      if (bound<separate) result.push({x,y,s,z:0,t:0,bound,
        score:(separate-bound)/(bound+1)/(1+(i+j)/70)});
      for (let h=j+1; h<length; ++h) for (const t of [-1,1]) {
        const z=d+1+h;
        let limit=parity[x]+parity[y]+parity[z];
        for (let m=0; m<variables.length; ++m) {
          const {e,k}=variables[m];
          limit+=Math.abs(pair[m]+(e<=z ? t*cofactor[k][z-e] : 0));
        }
        const total=separate+parity[z]+mass[d+1][z];
        if (limit<total) result.push({x,y,s,z,t,bound:limit,
          score:(total-limit)/(limit+1)/(1+(i+j+h)/70)});
      }
    }
    return result.sort((a,b)=>b.score-a.score).slice(0,40);
  }

  // Tabulate the entire set of jointly possible residuals on several small
  // windows. For coordinate n with magnitude M, (value+M)/2 ranges from 0
  // through M. Mixed radices encode these coordinates injectively.
  function exactWindows(d) {
    const patterns=[[1,2,3,4,5,6],[1,2,3,5,7],[1,3,5,7,8],[2,3,4,6,8]];
    const result=[];
    for (const offsets of patterns) {
      const sites=offsets.map(i=>d+i).filter(n=>n<=N);
      if (sites.length<3) continue;
      const maxima=sites.map(n=>mass[d+1][n]+parity[n]);
      const stride=[];
      let size=1;
      for (const v of maxima) { stride.push(size); size*=v+1; }
      if (size>1700000) continue;
      let initial=0;
      const differences=[];
      for (let e=d+1; e<=sites[sites.length-1]; ++e) for (const k of active[e]) {
        let diff=0;
        for (const [j,n] of sites.entries()) {
          const a=e<=n ? cofactor[k][n-e] : 0;
          diff+=a*stride[j];
          if (a<0) initial-=a*stride[j];
        }
        if (diff) differences.push(diff);
      }
      for (const [j,n] of sites.entries()) if (parity[n]) differences.push(stride[j]);
      const table=new Uint8Array(size), reached=[initial];
      table[initial]=1;
      for (const delta of differences) {
        const oldLength=reached.length;
        for (let j=0; j<oldLength; ++j) {
          const id=reached[j]+delta;
          if (!table[id]) { table[id]=1; reached.push(id); }
        }
      }
      if (reached.length<size*0.92) result.push({sites,maxima,stride,table});
    }
    return result;
  }

  // Construct valid multi-coefficient inequalities by cancelling the uncertainty
  // of affine columns. Tuning the directions affects only search cost.
  function regressions(d) {
    const maxLength=Math.min(N-d,30), all=[];
    const vars=[];
    for(let e=d+1;e<=d+maxLength;++e)
      for(const k of active[e])vars.push([e,k]);
    for(let end=7;end<=maxLength;end+=2){
      const length=Math.min(end,11), first=d+1+end-length;
      const cols=Array.from({length},(_,i)=>vars.map(([e,k])=>
        e<=first+i?cofactor[k][first+i-e]:0));
      for(let anchor of [length-1,length-3]){
        const weight=Array(length).fill(0), dot=cols[anchor].slice();
        weight[anchor]=1;
        for(let sweep=0;sweep<3;++sweep){
          let changed=false;
          for(let tt=0;tt<length;++tt){
            const j=sweep%2===0?length-1-tt:tt;
            if(j===anchor)continue;
            const old=weight[j];
            let best=0, bestScore=0;
            for(let u=-2;u<=2;++u){
              if(u===old)continue;
              let diff=parity[first+j]*(Math.abs(u)-Math.abs(old));
              const col=cols[j],step=u-old;
              for(let m=0;m<dot.length;++m)
                diff+=Math.abs(dot[m]+step*col[m])-Math.abs(dot[m]);
              if(diff<bestScore){bestScore=diff;best=step;}
            }
            if(best){
              weight[j]+=best;
              for(let m=0;m<dot.length;++m)dot[m]+=best*cols[j][m];
              changed=true;
            }
          }
          if(!changed)break;
        }
        const terms=weight.map((w,i)=>[first+i,w]).filter(x=>x[1]!==0);
        if(terms.length<4)continue;
        const allowance=terms.reduce((s,[n,w])=>s+Math.abs(w)*parity[n],0);
        const bound=allowance+dot.reduce((s,x)=>s+Math.abs(x),0);
        const sum=allowance+terms.reduce((s,[n,w])=>s+Math.abs(w)*mass[d+1][n],0);
        all.push({terms,bound,score:(sum-bound)/(1+bound)});
      }
    }
    const seen=new Set();
    return all.sort((a,b)=>b.score-a.score).filter(c=>{
      const id=JSON.stringify(c.terms);
      if(seen.has(id))return false;
      seen.add(id);return true;
    }).slice(0,12);
  }
  const checks=Array(N+1);
  for (let d=B+1; d<=N; ++d) {
    const windows=exactWindows(d), cuts=linearCuts(d);
    // Build an unrolled checker for these fixed small integer linear forms.
    // The coefficients and site indices come only from the tables above.
    const tests=[];
    function coefficient(n) {return "(r["+n+"]+v["+(n-d)+"])";}
    for (let j=0;j<windows.length;++j) {
      const {sites,stride,maxima}=windows[j];
      const terms=sites.map((n,i)=>stride[i]+"*("+coefficient(n)+"+"+maxima[i]+")");
      tests.push("if(!w["+j+"][("+terms.join("+")+")/2])return false;");
    }
    for (const {x,y,s,z,t,bound} of cuts) {
      const form=coefficient(x)+(s>0?"+":"-")+coefficient(y)+
        (z?(t>0?"+":"-")+coefficient(z):"");
      tests.push("if(Math.abs("+form+")>"+bound+")return false;");
    }
    for(const {terms,bound} of regressions(d)) {
      const form=terms.map(([n,w])=>w+"*"+coefficient(n)).join("+");
      tests.push("if(Math.abs("+form+")>"+bound+")return false;");
    }
    tests.push("return true;");
    const check = new Function("r","v","w",tests.join("\n"));
    const membership=windows.map(window=>window.table);
    checks[d]=(r,v)=>check(r,v,membership);
  }

  function solve(words, cap=Infinity, split=N, emit=null) {
    if (signature(reference,filterPrefix)!==signature(words,filterPrefix))
      throw Error("local windows require the first 22 coefficients");
    if (!Number.isInteger(split) || split<=B || split>N || (split<N && !emit))
      throw Error("invalid split boundary");
    configure(words);
    const fixed=signRows(words,B), residual=product(fixed,N), path=[];
    if(residual.slice(0,B+1).some(x=>Math.abs(x)>1)) throw Error("non-flat held input");
    let visited=0, capped=false, found=null;
    function canFinish(d,delta) {
      for(let n=d+1; n<=N; ++n)
        if(Math.abs(residual[n]+delta[n-d])>parity[n]+mass[d+1][n]) return false;
      return checks[d](residual,delta);
    }
    function visit(d) {
      if(++visited>cap) { capped=true; return; }
      const viable=feasibleByCoefficient[d][residual[d]+active[d].length+1];
      if(!viable)return;
      for(const {mask,delta} of viable) {
        path[d]=mask;
        if(d===N) {
          found=words.map((s,i)=>s.slice(0,Math.floor(B/(i+1))));
          for(let n=B+1;n<=N;++n)
            active[n].forEach((k,j)=>{found[k]+=(path[n]>>j)&1 ? "-" : "+";});
          return;
        }
        if(!canFinish(d,delta))continue;
        if(d===split) {
          let bits=0, position=0;
          for(let n=B+1;n<=d;++n) {
            bits+=path[n]*2**position;
            position+=active[n].length;
          }
          if(position>48)throw Error("split encoding exceeds exact integer range");
          emit(bits);
          continue;
        }
        for(let n=d+1;n<=N;++n)residual[n]+=delta[n-d];
        visit(d+1);
        for(let n=d+1;n<=N;++n)residual[n]-=delta[n-d];
        if(capped||found)return;
      }
    }
    visit(B+1);
    return {visited,complete:!capped,rows:found};
  }

  return solve;
}

module.exports={prepareAffine};
