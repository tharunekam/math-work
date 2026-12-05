'use strict';

function possibleBlocks(base,pack){const signed=base.signedSections,inside=signed.map(S=>new Set(S.map(Math.abs))),triples=signed.map(S=>new Set(base.template.map(t=>t.map(i=>Math.abs(S[i])).sort((a,b)=>a-b).join(','))));const live=Array.from({length:67},()=>new Uint8Array(67).fill(1));const key=b=>b.slice().sort((a,b)=>a-b).join(',');const fixed=base.rootBlocks;if(!fixed.every(b=>pack.some(a=>key(a)===key(b))))throw Error('missing fixed pencil');for(const b of fixed)for(let j=1;j<6;j++)for(let i=0;i<j;i++)live[b[j]][b[i]]=live[b[i]][b[j]]=0;
 const prior=new Set(pack.map(key)),owned=new Uint8Array(4489);for(const b of pack)for(let j=1;j<6;j++)for(let i=0;i<j;i++)owned[67*b[j]+b[i]]=1;const result=[],s=[],trace=inside.map(()=>[]);let states=0;
 function enumerate(selected){states++;if(s.length===6){for(let j=0;j<8;j++){const r=trace[j];if(r.length===2||r.length===3&&!triples[j].has(r.join(',')))return;}if(prior.has(s.join(',')))return;let cost=0;for(let j=1;j<6;j++)for(let i=0;i<j;i++)cost+=owned[67*s[j]+s[i]];result.push([cost,...s]);return;}
 for(let i=0;i+6-s.length<=selected.length;i++){const d=selected[i];if(inside.some((st,j)=>st.has(d)&&trace[j].length===3))continue;const newTrace=[];for(let j=0;j<8;j++)if(inside[j].has(d)){trace[j].push(d);newTrace.push(j);}s.push(d);enumerate(selected.slice(i+1).filter(x=>live[d][x]));s.pop();for(const j of newTrace)trace[j].pop();}}
 enumerate(Array.from({length:66},(_,i)=>i+1));return {result,states};}

function verifyConditional(v,B,w){
 const options=possibleBlocks(v,B),price=new Int32Array(4489),hist=Array(16).fill(0);let total=0,checked=0;
 for(const[a,b,n]of w.weights){if(!Number.isInteger(n)||n<=0||a<1||b>66||a>=b||price[67*b+a])throw Error('invalid price');price[67*b+a]=n;total+=n;}
 for(const [cost,...r] of options.result){hist[cost]++;if(cost>=w.baseline)continue;let s=0;for(let j=1;j<6;j++)for(let i=0;i<j;i++)s+=price[67*r[j]+r[i]];if(s<(w.baseline-cost)*w.denominator)throw Error('insufficient dual charge');checked++;}
 const bound=Math.ceil(((143-B.length)*w.baseline*w.denominator-total)/((15-w.baseline)*w.denominator));return {fixedCenterBlocks:v.rootBlocks.length,externalSections:v.signedSections.length,necessaryNewBlockCandidates:options.result.length,candidateSearchStates:options.states,byOldPairCost:hist,nontrivialPriceChecks:checked,priceNumerator:total,priceDenominator:w.denominator,baseline:w.baseline,minimumDeleted:bound};
}

const fs=require('node:fs');
const path=require('node:path');
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),'utf8'));
console.log(JSON.stringify(verifyConditional(read('../witness.json'),read('root-blocks.json'),read('conditional-prices.json')),null,2));
