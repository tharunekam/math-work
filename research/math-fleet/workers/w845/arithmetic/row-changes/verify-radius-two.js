"use strict";

// All degrees are unshifted. Run with node verify-radius-two.js radius-two.json.
// Try all unordered pairs of sign changes through weighted degree 68.
// Beyond this prefix, all nine factors and all output signs are free.
function checkRadiusTwo(packet) {
  const goal = 136;
  const first = 69;
  const parity = Array(goal + 1).fill(0);
  parity[0] = 1;
  let extent = Array(goal + 1).fill(0);
  extent[0] = 1;
  for (let w = 1; w <= 9; w++) {
    for (let d = w; d <= goal; d++) {
      parity[d] ^= parity[d - w];
      extent[d] += extent[d - w];
    }
  }
  if (Math.max(...extent) >= 2 ** 30) throw Error("unsafe coefficient range");

  function product(rows, bound, omitted, fixedThrough) {
    let prod = Array(bound + 1).fill(0);
    prod[0] = 1;
    for (let w = 1; w <= 9; w++) {
      if (w === omitted) continue;
      const next = prod.slice();
      for (let j = 1; j*w <= Math.min(fixedThrough,bound); j++) {
        const bit = rows[w-1][j-1];
        if (bit !== "+" && bit !== "-") throw Error("missing sign");
        const sign = bit === "+" ? 1 : -1;
        for (let d = j*w; d <= bound; d++) next[d] += sign * prod[d-j*w];
      }
      prod = next;
    }
    return prod;
  }
  function offsets(d) {
    return Array.from({length:9},(_,i)=>i+1).filter(w=>d%w===0);
  }
  const layers = Array.from({length:goal+1},(_,d)=>offsets(d));

  function tail(rows, maxNodes, poolDirections) {
    const res = product(rows,goal,0,first-1);
    const cof = Array.from({length:9},(_,i)=>product(rows,goal-first,i+1,first-1));
    const cap = Array.from({length:goal+2},()=>new Int32Array(goal+1));
    const actions = Array(goal+1);
    for (let d=goal; d>=first; d--) {
      const weights = layers[d];
      cap[d].set(cap[d+1]);
      for (const w of weights) {
        for (let n=d;n<=goal;n++) cap[d][n]+=Math.abs(cof[w-1][n-d]);
      }
      actions[d]=[];
      for (let m=0;m<(1<<weights.length);m++) {
        const v=new Int32Array(goal-d+1);
        for (let j=0;j<weights.length;j++) {
          const s=(m>>j)&1?1:-1;
          for(let n=d;n<=goal;n++) v[n-d]+=s*cof[weights[j]-1][n-d];
        }
        actions[d].push({v,m});
      }
    }
    // A sum or difference of two output equations gives another exact bound.
    // The score only chooses which valid inequalities to test at a node.
    const pairs=Array.from({length:goal+2},()=>[]);
    for(let d=first+1;d<goal;d++){
      for(let u=d;u<=Math.min(goal-1,d+6);u++){
        for(let v=u+1;v<=Math.min(goal,u+12);v++) for(const sign of [-1,1]){
          let room=parity[u]+parity[v];
          for(let e=d;e<=v;e++)for(const w of layers[e]){
            const x=u>=e?cof[w-1][u-e]:0;
            room+=Math.abs(x+sign*cof[w-1][v-e]);
          }
          const saved=cap[d][u]+cap[d][v]+parity[u]+parity[v]-room;
          if(saved>0)pairs[d].push({u,v,sign,room,score:saved/(1+room)});
        }
      }
      pairs[d].sort((a,b)=>b.score-a.score);
      pairs[d].length=Math.min(15,pairs[d].length);
    }
    const pools = {};
    for (const [key, directions] of Object.entries(poolDirections || {})) {
      const start=Number(key);
      if (!Number.isSafeInteger(start) || start<first || start>goal) throw Error("invalid pool degree");
      pools[start]=directions.map(y=>{
        if(y.length!==goal-start+1 || !y.every(Number.isSafeInteger)) throw Error("invalid pool vector");
        const t=y.map(BigInt);
        let bound=0n;
        for(let n=start;n<=goal;n++) if(parity[n]) bound+=t[n-start]<0n?-t[n-start]:t[n-start];
        for(let d=start;d<=goal;d++) for(const w of layers[d]){
          let value=0n;
          for(let n=d;n<=goal;n++) value+=t[n-start]*BigInt(cof[w-1][n-d]);
          bound+=value<0n?-value:value;
        }
        return {y,t,bound,fastBound:Number(bound)};
      });
    }
    let nodes=0, poolCuts=0;
    function visit(d) {
      if (++nodes>maxNodes) throw Error("node limit exceeded");
      if (d>goal) throw Error("flat witness survives the claimed exclusion");
      if(pools[d]) for(const cut of pools[d]){
        let est=0;
        for(let n=d;n<=goal;n++) est+=cut.y[n-d]*res[n];
        if(Math.abs(est)>cut.fastBound){
          let dot=0n;
          for(let n=d;n<=goal;n++) dot+=cut.t[n-d]*BigInt(res[n]);
          if((dot<0n?-dot:dot)>cut.bound){poolCuts++;return;}
        }
      }
      for(const {v} of actions[d]) {
        if (Math.abs(res[d]+v[0])>1) continue;
        let valid=true;
        for(let n=d+1;n<=goal;n++) {
          if (Math.abs(res[n]+v[n-d])>cap[d+1][n]+parity[n]) {valid=false;break}
        }
        if(valid) for(const q of pairs[d+1]) {
          const a=res[q.u]+v[q.u-d];
          const b=res[q.v]+v[q.v-d];
          if(Math.abs(a+q.sign*b)>q.room) {valid=false;break;}
        }
        if(!valid)continue;
        for(let n=d+1;n<=goal;n++) res[n]+=v[n-d];
        visit(d+1);
        for(let n=d+1;n<=goal;n++) res[n]-=v[n-d];
      }
    }
    visit(first);
    return {nodes,poolCuts};
  }

  return packet.cases.map(entry=>{
    const rows=entry.rows;
    const tally={source:entry.source,two_bit_trials:0,flat_neighbors:0,closures:0,nodes:0,poolCuts:0};
    const candidates=[];
    const coords=[];
    for(let w=1;w<=9;w++)for(let j=1;w*j<first;j++)coords.push([w-1,j-1]);
    for(let i=0;i<coords.length;i++)for(let j=i+1;j<coords.length;j++){
      tally.two_bit_trials++;
      const a=rows.slice();
      for(const [w,k] of [coords[i],coords[j]]) {
        const word=a[w];
        a[w]=word.slice(0,k)+(word[k]==="+"?"-":"+")+word.slice(k+1);
      }
      if(product(a,first-1,0,first-1).every(v=>Math.abs(v)<=1)){
        tally.flat_neighbors++;
        candidates.push({rows:a});
      }
    }
    for(const c of candidates) {
      const r=tail(c.rows,packet.nodeLimit,packet.pools);
      tally.closures++;
      tally.nodes+=r.nodes;
      tally.poolCuts+=r.poolCuts;
    }
    return tally;
  });
}
if(typeof module!=="undefined" && require.main===module) {
  const fs=require("node:fs");
  const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(checkRadiusTwo(packet),null,2));
}
