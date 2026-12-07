import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {residueHashBound} from './ResidueHash.mjs';
import {exactMixedLow, factorGroups, uniformMixedSharp, tailPower} from './powers-arithmetic.mjs';
import {readCore, sieveRows, supplemental, certifiedPrime, hints, verifiedCaps, groupedUpperBound} from './check-7-cubic.mjs';

const D=1n<<80n, regular=30774088320338620953867n;
const ceil=(n,d)=>(n+d-1n)/d;
const localCaps=verifiedCaps;
const partialCaps=JSON.parse(readFileSync(new URL('seven-partial-residue-caps.json',import.meta.url),'utf8'));
function cubeRoot(n){
  let lo=0n,hi=1n;
  while(hi**3n<=n)hi*=2n;
  while(lo+1n<hi){
    const mid=(lo+hi)/2n;
    if(mid**3n<=n)lo=mid;
    else hi=mid;
  }
  return lo;
}
function pricePartial(group, cap, window){
  const a=BigInt(group.a),h=BigInt(group.T)/2n,d=BigInt(cap.d);
  assert.equal(Number(d),Number(group.T)/(group.k?6:2));
  assert(d>BigInt(window));
  assert.deepEqual(group.explicit,cap.rows.map(row=>row[0]));
  const cg=cubeRoot(864n*a*a*h*h);
  const original=group.charge.map(BigInt);
  const tightened=[...original];
  for(const [prime,even,odd] of cap.rows){
    const p=BigInt(prime),linear=48n*h*h/p;
    const bound=cg>linear?cg:linear;
    const capped=bound<2n*h?bound:2n*h;
    const prior=ceil(D*(group.k?9n:1n)*capped,(group.k?4n:1n)*h*h);
    const b=residueHashBound(prime,Number(d),21);
    assert.deepEqual(b,[even,odd]);
    for(const side of [0,1]){
      const exactUpper=ceil(D*BigInt(b[side]),16n*d*d);
      tightened[side]-=prior;
      tightened[side]+=exactUpper<prior?exactUpper:prior;
    }
  }
  assert(tightened.every(n=>n>=0n));
  return tightened;
}

const pairs=rows=>new Map(rows.map(r=>[[r.a,r.k].join('/'),r]));
const maxJ=64;
const results=new Map;
for(let m=1;m<15;m++){
  const records=sieveRows.filter(r=>r.m===m);
  const lookup=pairs([...supplemental.filter(r=>m===1),...records]);
  const generic=uniformMixedSharp(7n**BigInt(m),400n);
  const low=pairs(m<=6?exactMixedLow(7,records,readCore,m<=3?40000:90000,m<=3?190:0,m).parts:[]);
  const factors=pairs(m<=6?factorGroups(7,m,records,hints,certifiedPrime,m<=3?351:0):[]);
  const row=[];
  for(const term of generic.rows){
    const a=Number(term.a),k=term.k,key=[a,k].join('/');
    if(k>maxJ+1)continue;
    const value=[BigInt(term.charge),BigInt(term.charge)];
    const lower=charges=>{
      for(const side of [0,1])if(BigInt(charges[side])<value[side])value[side]=BigInt(charges[side]);
    };
    const grouped=groupedUpperBound(7,m,a,k,lookup.get(key),certifiedPrime);
    lower([grouped,grouped]);
    if(low.has(key))lower(low.get(key).charge);
    const f=factors.get(key);
    if(f){
      lower(f.charge);
      if(partialCaps[f.T])lower(pricePartial(f,partialCaps[f.T],m<=3?351:0));
      const mask=localCaps[f.T];
      if(mask){
        assert.equal(f.unknown.length,0);
        assert.equal(mask.d,Number(f.T)/(k?6:2));
        assert.deepEqual(f.explicit,mask.rows.map(e=>e[0]));
        const v=[0n,0n],width=BigInt(mask.d);
        for(const entry of mask.rows)for(const side of [0,1]){
          v[side]+=ceil(D*BigInt(entry[side+1]),16n*width*width);
        }
        lower(v);
      }
    }
    if(m===1&&k<=1)lower([0n,0n]); // Already in the four-prime joint core.
    row.push({a,k,charge:value});
  }
  results.set(m,row);
}
function bounded(maxA,maximalJ){
  const unlimited=maxA===null;
  const additional=unlimited?tailPower(7n,15n):0n;
  assert(unlimited||Number.isSafeInteger(maxA)&&maxA<=14);
  const numerators=[0,1].map(side=>{
    const p=readCore[1].parities[side];
    let costs=regular+additional;
    for(let m=1;m<=(unlimited?14:maxA);m++){
      for(const term of results.get(m))if(term.k<=maximalJ+1)costs+=term.charge[side];
    }
    return String(BigInt(p.base)*D-BigInt(p.total)*costs);
  });
  return {maximum7:maxA,maximum3:maximalJ,denominator:String(BigInt(readCore[1].parities[0].total)*D),numerators};
}
const claims=[[null,4],[4,6],[5,5],[4,8],[6,5]].map(args=>bounded(...args));
const output=JSON.parse(readFileSync(new URL('seven-transverse-results.json',import.meta.url),'utf8'));
assert.deepEqual(claims,output);
assert(claims.slice(0,3).every(r=>r.numerators.every(n=>BigInt(n)>0n)));
assert(claims.slice(3).every(r=>BigInt(r.numerators[1])>0n));
console.log('Exact restricted 7-adic / 3-adic bounds',JSON.stringify(claims));

export {results as retainedPrices, readCore, sieveRows, certifiedPrime, hints};
