import {cyclotomic} from '../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import {fastInverse} from './rank-one-towers/chart.mjs';
import {splitField} from './split-field.mjs';
import {dyadicSupport} from './dyadic-direction.mjs';

function verifyDirections(m,cyclotomic,fastInverse,splitField,dyadicSupport){
  const K=fastInverse(cyclotomic(m)),S=splitField(m,20),counters={},support=dyadicSupport(S,20,counters),samples=[];
  function add(v){const word=S.word(v),exact=word.terms.reduce((x,i)=>K.add(x,K.z(i)),K.zero);if(K.eq(exact,K.zero))return;const direction=K.div(exact,K.sigma(exact,-1));samples.push({word,exact,direction})}
  for(let j=0;j<6;j++){add([j]);add([0,j+1]);add([j+1,2*j+3,3*j+2]);add([j+1,3*j+2,4*j+3,7*j+4])}
  if(m%30===0){const t=[0,m/5,m-m/5,m/3];for(const k of [0,1,3])add(t.map(i=>i+k));}
  let pairs=0,nonroots=0,negative=0;
  for(const x of samples){if(S.rootIndex(x.word)!==(K.rootKeys.has(K.key(x.exact))?Array.from({length:m},(_,i)=>i).find(i=>K.eq(K.z(i),x.exact)):-1))throw Error('root index');for(const y of samples){const ratio=K.mul(x.direction,K.sigma(y.direction,-1)),rr=K.rootKeys.has(K.key(ratio)),dy=(ratio.d&(ratio.d-1n))===0n;if(S.equal(x.word,y.word)!==K.eq(x.exact,y.exact)||S.proportional(x.word,y.word)!==rr||support(x.word,y.word)!==dy)throw Error('arithmetic comparison '+m);pairs++;if(dy&&!rr)nonroots++;if(!dy)negative++}}
  if(m%30===0&&!nonroots)throw Error('absent nontorsion test');
  return {m,degree:K.D,splitPrime:S.p,samples:samples.length,pairs,dyadicNontorsion:nonroots,unsupported:negative};
}
const orders=[12,18,24,30,42,60,66,90,150,180,270];
console.log(JSON.stringify(orders.map(m=>verifyDirections(m,cyclotomic,fastInverse,splitField,dyadicSupport)),null,2));
