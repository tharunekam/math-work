import assert from 'node:assert/strict';

function smallWitnesses(r,maxD){const n=[0,1,0,6,2,26][r],size=2**(2*r);let left=0;for(let i=0;i<r;i++){const x=1-r+i;left|=(x===0?1:(n>>(-x-1))&1)<<i;}let states=new Map(Array.from({length:2**r},(_,z)=>[left+(z<<r),z]));const hits={};for(let D=1;D<=maxD;D++){const next=new Map();for(const [state,word] of states){for(let b=0;b<2;b++){let w=state+b*size;const raw=word+b*2**(r+D-1);for(let t=0;t<r;t++)w^=(w>>>1)|(w>>>2);if(w&1){if(hits[D]===undefined||raw<hits[D])hits[D]=raw;}else{const s=(state>>>1)+b*(size/2);if(!next.has(s)||raw<next.get(s))next.set(s,raw);}}}states=next;}return hits;}
function tails(r){const E=[0,63,36,45,40,43][r],M=12,k=12;const done={};for(let e=0;e<131072;e++){const w=3*r+k+3;let row=Array.from({length:w},(_,i)=>{const x=M-2*r+i;return x<=M?(E>>((x-1)%6))&1:(e>>(x-M-1))&1;});for(let t=0;t<r;t++)row=Array.from({length:row.length-2},(_,i)=>row[i]^(row[i+1]|row[i+2]));const j=row.findIndex(v=>v===1)-r;if(j>=7&&j<=12&&done[j]===undefined)done[j]=e;if(Object.keys(done).length===6)break;}return done;}
const seeds=[{"r":1,"small":{"1":0,"2":1,"3":3,"4":7,"5":15,"6":31,"7":63,"8":127,"9":255,"10":511,"11":1023,"12":2047,"13":4095,"14":8191,"15":16383,"16":32767,"17":65535,"18":131071},"tail":{"7":63,"8":127,"9":255,"10":511,"11":1023,"12":2047}},{"r":2,"small":{"1":3,"2":0,"3":8,"4":28,"5":4,"6":68,"7":228,"8":36,"9":548,"10":1828,"11":292,"12":4388,"13":14628,"14":2340,"15":35108,"16":117028,"17":18724,"18":280868},"tail":{"7":228,"8":36,"9":548,"10":1828,"11":292,"12":4388}},{"r":3,"small":{"1":4,"2":0,"3":7,"4":19,"5":3,"6":61,"7":67,"8":29,"9":493,"10":541,"11":237,"12":3949,"13":4333,"14":1901,"15":31597,"16":34669,"17":15213,"18":252781},"tail":{"7":67,"8":29,"9":493,"10":541,"11":237,"12":3949}},{"r":4,"small":{"1":3,"2":0,"3":28,"5":56,"6":136,"7":232,"8":8,"9":152,"10":920,"11":1032,"12":8088,"13":3992,"14":552,"15":9768,"16":58920,"17":66088,"18":517672},"tail":{"7":232,"8":8,"9":152,"10":920,"11":1032,"12":8088}},{"r":5,"small":{"1":8,"2":0,"3":19,"5":39,"6":123,"7":71,"8":7,"9":539,"10":267,"11":1019,"12":2315,"13":4587,"14":491,"15":7195,"16":17131,"17":39963,"18":148203},"tail":{"7":71,"8":7,"9":539,"10":267,"11":1019,"12":2315}}];
const west=[0,1,0,6,2,26], east=[0,63,36,45,40,43];
let cases=0,updates=0,checkedDistances=0;
for(const {r,small,tail} of seeds){
  assert.deepEqual(smallWitnesses(r,18),small);
  assert.deepEqual(tails(r),tail);
  const distances=[...Array(255).keys()].map(i=>i+1).concat([511,1000,1024,4096,10001]);
  for(const D of distances){
    if(D===4&&r>=4)continue;
    const q=D<19?0:Math.floor((D-19)/6), cut=12+6*q;
    const e=D<19?small[D]:tail[7+(D-19)%6];
    assert.notEqual(e,undefined);
    const bound=D<19?24:cut+16, bias=r+7, width=2*bias+bound+1;
    let row=new Uint8Array(width);
    for(let x=-5;x<=bound;x++){
      row[x+bias]=x<0?(west[r]>>(-x-1))&1:x===0?1:
        D>=19&&x<=cut?(east[r]>>((x-1)%6))&1:(e>>(x-(D<19?0:cut)-1))&1;
    }
    for(let t=0;t<r;t++){assert.equal(row[bias],1);
      const next=new Uint8Array(width);
      for(let j=1;j+1<width;j++)next[j]=row[j-1]^(row[j]|row[j+1]);
      updates+=width-2;row=next;
    }
    assert.equal(row[bias],0);
    for(let j=1;j<D;j++)assert.equal(row[bias+j],0);
    assert.equal(row[bias+D],1);checkedDistances+=D;cases++;
  }
}
console.log(JSON.stringify({cases,updates,checkedDistances,largest:10001,
  smallExplicit:seeds.reduce((s,r)=>s+Object.keys(r.small).length,0),
  periodSixExtensions:seeds.reduce((s,r)=>s+Object.keys(r.tail).length,0)},null,2));
