'use strict';
const assert = require('node:assert/strict');
const {context95} = require('./five95.cjs');
const {makeContext} = require('./opposite.cjs');
const {speedWord,fastStats} = require('./fast-opposite.cjs');
const controls={
  "21": {
    "size": 41,
    "word": "36690623104743760592787229595",
    "left": 22
  },
  "22": {
    "size": 40,
    "word": "34060000521262327508626590619",
    "left": 22
  },
  "31": {
    "size": 41,
    "word": "36753425709238937808066164919",
    "left": 20
  },
  "32": {
    "size": 41,
    "word": "33976922152332261286293649591",
    "left": 20
  }
};

function independentCapacity(tail) {
  const cells = 23, limit = 2 ** cells;
  const exact = new Uint8Array(limit), histogram = Array(cells + 1).fill(0);
  const prohibitions = Array.from({length: cells}, (_, i) => {
    const triples = [];
    for (let d = 1; i + 3*d < 28; d++)
      triples.push((1 << (i+d)) | (1 << (i+2*d)) | (1 << (i+3*d)));
    return triples;
  });
  // Generate in descending physical order. Every newly completed progression
  // has the newly inserted site as its least member.
  function visit(i, selected, size) {
    if (i < 0) {
      exact[selected & (limit-1)] = size;
      histogram[size]++;
      return;
    }
    visit(i-1, selected, size);
    if (prohibitions[i].every(t => (selected & t) !== t))
      visit(i-1, selected | (1 << i), size+1);
  }
  visit(cells-1, tail << cells, 0);
  for (let step = 1; step < limit; step *= 2)
    for (let base = 0; base < limit; base += 2*step)
      for (let j = base; j < base+step; j++)
        exact[j+step] = Math.max(exact[j+step], exact[j]);
  return {exact, histogram};
}

function free(x,width) {
  for(let d=1;3*d<width;d++)
    for(let i=0;i+3*d<width;i++){
      const a=BigInt(i), s=BigInt(d);
      const p=(1n<<a)|(1n<<(a+s))|(1n<<(a+2n*s))|(1n<<(a+3n*s));
      if ((x&p) === p) return false;
    }
  return true;
}

function testGeometry(R,ctx) {
  const tail=31^(1<<R), mask45=(1n<<45n)-1n, mask23=(1n<<23n)-1n, mask22=(1n<<22n)-1n;
  let fixtures=0, freeCases=0;
  for (const L of [2,3]) {
    const head=31^(1<<L), ends=BigInt(head)|(BigInt(tail)<<90n);
    function test(w) {
      const left=Number(w&mask45), low=left%(1<<22), high=Math.floor(left/(1<<22));
      const near=Number((w>>45n)&mask22), far=Number((w>>67n)&mask23);
      const available=ctx.baseFar(left);
      const reduced=free(BigInt(left),45) && available>=0 && (far&available)===far &&
        ctx.farCapacity[far]===far.toString(2).replace(/0/g,'').length &&
        !ctx.rules.some(([l,h,n,f])=>(low&l)===l && (high&h)===h && (near&n)===n && (far&f)===f);
      assert.equal(reduced,free(w,95),[L,R,w.toString()].join('/'));
      fixtures++; if(reduced) freeCases++;
    }
    test(ends);
    for(let d=1;3*d<95;d++) for(let i=0;i+3*d<95;i++) {
      let board=ends;
      for(let j=0;j<4;j++) {
        const x=i+j*d;
        if(x!==L && x!==90+R) board|=1n<<BigInt(x);
      }
      test(board);
    }
    let seed=4567+2*L+R;
    for(let t=0;t<512;t++) {
      let board=ends;
      for(let x=5;x<90;x++) {
        seed=(Math.imul(seed,1664525)+1013904223)>>>0;
        if((seed>>>28)<1+(t%4))board|=1n<<BigInt(x);
      }
      test(board);
    }
  }
  return {fixtures,freeCases};
}

function verifyPositive(R,ctx) {
  ctx.capacity=makeContext().capacity;
  const counts=[];
  for(const L of [2,3]) {
    const control=controls[String(L)+R], w=BigInt(control.word);
    const left=Number(w&((1n<<45n)-1n)), need=control.size-4-control.left;
    const near=Number((w>>45n)&((1n<<22n)-1n)), far=Number((w>>67n)&((1n<<23n)-1n));
    if(Number(w&31n)!==(31^(1<<L)) || Number(w>>90n)!==(31^(1<<R)) || !free(w,95))throw Error('positive control geometry');
    let found=false;
    const stats=fastStats();
    speedWord(left,need,ctx,stats,undefined,(_left,n,allowed,remaining)=>{
      if(n===near && (far&allowed)===far && far.toString(2).replace(/0/g,'').length===remaining)found=true;
    });
    if(!found)throw Error('positive control was pruned '+L+'/'+R);
    counts.push({L,size:control.size,word:control.word,near:stats.nearNodes,residual:stats.active});
  }
  return counts;
}

function verify(R) {
  const tail=31^(1<<R), ctx=context95(R,null);
  const {exact,histogram}=independentCapacity(tail);
  for(let i=0;i<exact.length;i++)if(exact[i]!==ctx.farCapacity[i])throw Error('capacity mismatch '+R+'/'+i);
  return {R, masks:exact.length, maximum:exact.at(-1), histogram, ...testGeometry(R,ctx), positive:verifyPositive(R,ctx)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify([verify(1),verify(2)]));
