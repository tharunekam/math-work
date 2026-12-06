"use strict";

const {signRows, product} = require("./frozen-raw-search");

// Local windows extend at most 23 steps ahead, so their sign weights use
// only the first 22 coefficients of other factors. Reuse those tables across
// the family. Full future correction columns are updated on demand.
function prepareEscape(reference, B, N, comparison, options={}) {
  if (!Number.isInteger(B) || !Number.isInteger(N) || B < 1 ||
      N <= B || N >= 2*(B+1) || N > 200) throw Error("unsupported affine horizon");
  const {earlyCut=74,distanceCut=105,minimumDistance=5,middleCut=91,minimumMiddleDistance=0,otherCut=0,otherRef=null}=options;
  if(!(0<earlyCut && earlyCut<=distanceCut && distanceCut<N) || comparison.some((w,i)=>w.length<Math.floor(distanceCut/(i+1))))throw Error("bad escape window");
  const shared = N - B - 1;
  const filterPrefix = Math.min(shared, 22);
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
        let mismatches=0;
        for(const [bit,k] of active[d].entries()) {
          if(k%2===0 && d<=distanceCut && (((mask>>bit)&1)===1)!==(comparison[k][d/(k+1)-1]==="-"))mismatches++;
        }
        let otherMismatch=0;
        if(otherCut&&d<=otherCut)for(const [bit,k] of active[d].entries())
          if(k%2===0&&(((mask>>bit)&1)===1)!==(otherRef[k][d/(k+1)-1]==="-"))otherMismatch++;
        choices[d].push({mask,delta,mismatches,otherMismatch});
      }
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

  const cuts=Array(N+1), windows=Array(N+1);
  for (let d=B+1; d<=N; ++d) { cuts[d]=linearCuts(d); windows[d]=exactWindows(d); }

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
      for(const {sites,maxima,stride,table} of windows[d]) {
        let id=0;
        for(const [j,n] of sites.entries())
          id+=stride[j]*(residual[n]+delta[n-d]+maxima[j])/2;
        if(!table[id])return false;
      }
      for(const {x,y,s,z,t,bound} of cuts[d]) {
        let value=residual[x]+delta[x-d]+s*(residual[y]+delta[y-d]);
        if(z)value+=t*(residual[z]+delta[z-d]);
        if(Math.abs(value)>bound)return false;
      }
      return true;
    }
    function visit(d, early, middle, distance, other) {
      if(++visited>cap) { capped=true; return; }
      for(const {mask,delta,mismatches,otherMismatch} of choices[d]) {
        const nextOther=other+otherMismatch;
        if(otherCut===d && !nextOther)continue;
        const nextEarly=early+(d<=earlyCut?mismatches:0);
        const nextDist=distance+mismatches;
        const nextMiddle=middle+(d<=middleCut?mismatches:0);
        if(d===middleCut && nextMiddle<minimumMiddleDistance)continue;
        if((d===earlyCut && nextEarly===0)||(d===distanceCut && nextDist<minimumDistance))continue;
        if(Math.abs(residual[d]+delta[0])>parity[d]) continue;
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
        visit(d+1,nextEarly,nextMiddle,nextDist,nextOther);
        for(let n=d+1;n<=N;++n)residual[n]-=delta[n-d];
        if(capped||found)return;
      }
    }
    let initialEarly=0,initialMiddle=0,initialDistance=0,initialOther=0;
    for(let k=1;k<=9;k+=2) {
      for(let j=1;j*k<=Math.min(B,distanceCut);j++) {
        if(otherCut&&j*k<=otherCut&&words[k-1][j-1]!==otherRef[k-1][j-1])initialOther++;
        if(words[k-1][j-1]!==comparison[k-1][j-1]) {
          initialDistance++;
          if(j*k<=earlyCut)initialEarly++;
          if(j*k<=middleCut)initialMiddle++;
        }
      }
    }
    if((B<earlyCut||initialEarly>0)&&(B<middleCut||initialMiddle>=minimumMiddleDistance)&&
       (B<distanceCut||initialDistance>=minimumDistance))
      if(!otherCut||B<otherCut||initialOther)visit(B+1,initialEarly,initialMiddle,initialDistance,initialOther);
    return {visited,complete:!capped,rows:found};
  }

  return solve;
}

module.exports={prepareEscape};
