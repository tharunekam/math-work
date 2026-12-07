'use strict';
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const geo=require('./verify-short-odd-principal-splits.cjs').verify(false),sets=new Map();
 for(const L of [50,52,54])for(const z of require('./short-odd-principal-split-sieve-'+L+'.json').details)for(const [k,tag] of z.rows)if(tag==='population'){if(!sets.has(z.n))sets.set(z.n,[]);sets.get(z.n).push(k);}
 const queries=[...sets].sort((a,b)=>a[0]-b[0]).map(([n,ks])=>({n,ks}));
 const v=require('./short-odd-unrestricted-54.json');
 if(v.L!==54||v.threshold!==1000000000||!same(queries,v.details.map(z=>({n:z.n,ks:z.rows.map(r=>r[0])}))))throw Error('candidate coverage');
 if(replay&&!same(v,require('./opposite-terminal-population-sieve.cjs').sieve(queries,54,1000000000)))throw Error('signed circle replay');
 const remain=[];let elim=0;for(const z of v.details)for(const [k,tag,o] of z.rows){
  if(tag==='diameter'&&o.length&&o.every(a=>a[1]==='diameter'&&a[3]>a[0])){elim++;continue;}
  if(tag!=='undecided'||o.length!==1||o[0][1]!=='undecided')throw Error('additional viable diameter');remain.push([z.n,k,o[0][0]]);
 }
 const target=[[1511,49,51],[1653,50,52],[1663,50,52],[1795,50,52],[1795,51,52],[1819,51,52],[1957,51,53]];
 if(elim!==100||!same(remain,target))throw Error('exact last candidates');
 const known=require('./all-opposite-terminal-splits-50.json'),extra=require('./short-odd-torus-obstruction-1819.json');
 for(const n of [1511,1653,1795]){const i=known.excluded.find(z=>z.n===n);if(!i||i.cap!==target.find(r=>r[0]===n)[2]||!Number.isInteger(i.unit)||!['diagonal','antidiagonal'].includes(i.coset))throw Error('prior actual distance');}
 if(extra.n!==1819||extra.cap!==52||extra.halfwords!==1664074||!extra.rows.some(r=>same(r,[322,null,null]))||322**2%1819!==1)throw Error('CRT scalar');
 if(replay&&!same(extra,require('./compact-projective-flag-distance.cjs').torusDistancesCompact(1819,52)))throw Error('torus replay');
 const levels=known.levels.filter(z=>[1663,1957].includes(z.n)).map(z=>[z.n,z.D,z.splits,z.terminal,z.preceding]);if(!same(levels,[[1663,52,[50],30,552],[1957,53,[51],34,864]]))throw Error('physical terminal signs');
 return {shortOddLevels:geo.levels,exponents:geo.exponents,eliminatedByCircle:elim,actualMixedLevels:levels};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
