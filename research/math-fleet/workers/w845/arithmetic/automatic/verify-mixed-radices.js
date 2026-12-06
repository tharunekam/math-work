"use strict";

// node verify-mixed-radices.js MAX_RADIX LAST_DEGREE trie|quotient
// Every row and every place may independently use any radix in [2,MAX_RADIX].
function finiteDigitWords(length, radices) {
  const nodes = [[-1,-1]], strides = [];
  function schedule(stride) {
    if (stride <= length) {
      for (const b of radices) {
        strides.push([stride,b]); schedule(stride*b); strides.pop();
      }
      return;
    }
    const labels = new Map(), factors = Array.from({length:length+1},()=>[]);
    for (const [s,b] of strides) {
      for(let d=1;d<b && s*d<=length;d++) labels.set(s*d,labels.size);
    }
    for(let j=1;j<=length;j++)for(const [s,b] of strides) {
      const d=Math.floor(j/s)%b;
      if(d)factors[j].push(labels.get(s*d));
    }
    if(labels.size>25)throw Error("digit-label mask exceeds implementation limit");
    for(let bits=0;bits<2**labels.size;bits++) {
      let state=0;
      for(let j=1;j<=length;j++) {
        let v=0;
        for(const k of factors[j])v^=(bits>>>k)&1;
        if(nodes[state][v]<0){nodes[state][v]=nodes.length;nodes.push([-1,-1]);}
        state=nodes[state][v];
      }
    }
  }
  schedule(1);
  return nodes;
}

function quotientWords(radices) {
  const memo=new Map([["",true]]);
  function admits(word) {
    if(memo.has(word))return memo.get(word);
    const sign=n=>n===0||word[n-1]==="+"?1:-1;
    let ok=false;
    for(const b of radices) {
      let consistent=true;
      for(let n=b+1;n<=word.length;n++)if(sign(n)!==sign(n-n%b)*sign(n%b)){
        consistent=false;break;
      }
      if(!consistent)continue;
      let high="";
      for(let n=b;n<=word.length;n+=b)high+=word[n-1];
      if(admits(high)){ok=true;break;}
    }
    memo.set(word,ok);return ok;
  }
  const nodes=[{word:"",edges:null}];
  return function edges(id) {
    const p=nodes[id];
    if(!p.edges){
      p.edges=[];
      for(const s of ["+","-"]){
        const word=p.word+s;
        if(admits(word)){p.edges.push(nodes.length);nodes.push({word,edges:null});}
        else p.edges.push(-1);
      }
    }
    return p.edges;
  };
}

function verifyMixed(maxRadix,D,mode) {
  if(!Number.isSafeInteger(D)||D<1||!Number.isSafeInteger(maxRadix)||maxRadix<2||
     !["trie","quotient"].includes(mode))throw Error("invalid request");
  const bases=Array.from({length:maxRadix-1},(_,j)=>j+2);
  // The absolute values of every partial product and convolution sum are bounded by this count.
  const bound=Array(D+1).fill(0n);bound[0]=1n;
  for(let w=1;w<=9;w++)for(let n=w;n<=D;n++)bound[n]+=bound[n-w];
  if(bound.some(v=>v>=2n**52n))throw Error("exact Number range exceeded");
  const tries=mode==="trie"?Array.from({length:9},(_,j)=>finiteDigitWords(Math.floor(D/(j+1)),bases)):null;
  const dynamic=mode==="quotient"?quotientWords(bases):null;
  const transition=(j,id)=>tries?tries[j][id]:dynamic(id);
  const state=Array(9).fill(0), count=Array(D+1).fill(0);
  const by=Array.from({length:D+1},(_,n)=>Array.from({length:9},(_,i)=>i).filter(i=>n%(i+1)===0));
  const pairs=mode==="trie"?
     [[0,1],[2,3],[4,5],[6,7],[9,10],[11,12],[13,14],[15,8]]:
     [[0,1],[9,2],[10,3],[11,4],[12,5],[13,6],[14,7],[15,8]];
  const coeff=Array.from({length:17},()=>new Float64Array(D+1));
  for(let row of coeff)row[0]=1;
  const tmp=Array.from({length:D+1},()=>new Float64Array(8));
  let visits=0,last=0,witness=[];
  function search(n) {
    visits++;if(n>D)return;
    const inside=tmp[n],slots=by[n];
    let base=0;
    for(let k=0;k<8;k++){
      const [a,b]=pairs[k];let val=0;
      for(let j=1;j<n;j++)val+=coeff[a][j]*coeff[b][n-j];
      inside[k]=val;base+=val;
    }
    function choose(t,sum) {
      if(t<slots.length) {
        const i=slots[t],old=state[i],next=transition(i,old);
        for(let bit=0;bit<2;bit++){
          if(next[bit]<0||(n===1&&bit===1))continue;
          state[i]=next[bit];coeff[i][n]=1-2*bit;choose(t+1,sum+1-2*bit);
        }
        state[i]=old;return;
      }
      if(Math.abs(sum)>1)return;
      for(let k=0;k<8;k++){
        const [a,b]=pairs[k];
        coeff[9+k][n]=inside[k]+coeff[a][n]+coeff[b][n];
      }
      if(coeff[16][n]!==sum)throw Error("coefficient discrepancy");
      count[n]++;
      if(n>last) {
        last=n;witness=Array.from({length:9},(_,i)=>{
          let s="";
          for(let d=i+1;d<=n;d+=i+1)s+=coeff[i][d]===1?"+":"-";
          return s;
        });
      }
      search(n+1);
    }
    choose(0,base);
  }
  search(1);
  if(!Number.isSafeInteger(visits))throw Error("count range exceeded");
  return {maxRadix,D,mode,last,visits,count,witness};
}

if(typeof module!=="undefined") {
  module.exports={verifyMixed};
  if(require.main===module) {
    const [b,d,mode]=process.argv.slice(2);
    console.log(JSON.stringify(verifyMixed(Number(b),Number(d),mode),null,2));
  }
}
