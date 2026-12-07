import {verify} from './verify.mjs';
const rows=verify(1000000);
const observed={bound:1000000,signatures:rows.reduce((a,s)=>a+s.fields.length,0),pairProjections:rows.reduce((a,s)=>a+s.pairs.reduce((b,t)=>b+t.matches,0),0),incidences:rows.reduce((a,s)=>a+s.fields.reduce((b,t)=>b+t.hits.length,0),0),modelAlternatives:rows.flatMap(s=>s.fields.flatMap(f=>f.hits.filter(t=>t.join('/')!==s.source.join('/')).map(abc=>({source:s.source,heights:f.heights,abc}))))};
if(JSON.stringify(observed)!==JSON.stringify({"bound":1000000,"signatures":120,"pairProjections":3162,"incidences":93,"modelAlternatives":[{"source":[1,2,53],"heights":["1","8","25"],"abc":[2,15,767]},{"source":[1,2,53],"heights":["1","12","25"],"abc":[53,80,106133]},{"source":[1,5,26],"heights":["1","4","24"],"abc":[5,1457,30602]}]}))throw Error('million-cube mismatch');
console.log(JSON.stringify(observed));
