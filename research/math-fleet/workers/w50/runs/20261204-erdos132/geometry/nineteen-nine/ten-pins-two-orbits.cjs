'use strict';
const H=require('./two-hexagons-nine.cjs');
const P=require('../verify_ten_pentagons.js');
const R=P.pentagonPolynomialRing();
const pent=[];
for(const mode of [0,1]){
 const r=P.enumeratePentagonExtensions(R,mode,[0,252],2);
 const ok=Array.from({length:5},(_,j)=>R.pack([R.root(2*j),R.zero,R.root(j),R.zero,R.one]));
 if(r.seeds!==252||r.generic.length||r.verdict.length!==(mode?5:0)||r.verdict.some(p=>!ok.includes(p.p)))throw Error('unexpected pentagon support');
 pent.push({mode,seeds:r.seeds,generic:r.generic,finite:r.verdict});
}
const hex=[];
for(let j=0;j<6;j++){
 const pins=j<5?[1,3,5,...[6,7,8,9,10].filter(i=>i!==j+6)]:[1,3,6,7,8,9,10];
 const r=H.project(pins),roots=[...new Set(r.finite.flatMap(w=>w.factors))];
 for(const s of roots)H.quotient(H.sub(H.mono(18,H.I),[H.I]),s.split(';').map(c=>c.split(',').map(BigInt)));
 if(r.generic.length!==1||r.generic[0].join(',')!=='0,0,0'||r.finite.length!==6||roots.length!==4)throw Error('unexpected hexagon support');
 hex.push({pins,...r});
}
console.log(JSON.stringify({pent,hex}));
