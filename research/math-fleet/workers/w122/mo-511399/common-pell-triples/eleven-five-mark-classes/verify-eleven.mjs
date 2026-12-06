import {readFileSync} from 'node:fs';
function gatherAll(read){
 const family=[];
 const form=(abc,rows)=>{const models=new Map;for(const {abc:a,x,y} of rows){const k=a.join(',');if(!models.has(k))models.set(k,{abc:a.map(String),marks:[]});models.get(k).marks.push([String(x),String(y)]);}return {abc:abc.map(String),models:[...models.values()]};};
 const flatten=models=>models.flatMap(m=>m.marks.map(([x,y])=>({abc:m.abc,x,y})));
 const c0=read('../all-origins-21840f.json').normalizations.rows;family.push(form([1,5,26],c0.flatMap(m=>m.positive.map(([x,y])=>({abc:m.abc,x,y})))));
 const c1=read('../five-mark-1-2-53/complete-class.json');family.push(form(c1.configuration.abc,c1.charts.rows));
 for(const c of read('../two-more-five-mark-classes/classifications.json'))family.push(form(c.configuration.abc,c.charts.rows));
 const c2=read('../five-mark-1-571-27409/class.json');family.push(form(c2.configuration.abc,c2.charts.rows));
 for(const n of [4,5]){const c=read('../five-mark-ranks-four-five/rank-'+n+'.json');family.push(form(c.configuration.abc,flatten(c.charts.models)));}
 for(const n of read('curves.json')){const c=read('curve-'+n+'.json');family.push(form(c.cfg.abc,flatten(c.charts.models)));}
 const fKeys=new Set,keys=new Set,counts={};let marks=0;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 for(const f of family){const [a,b,c]=f.abc.map(BigInt),p=c*(b-a),q=b*(c-a),N=256n*(p*p-p*q+q*q)**3n,D=(p*q*(q-p))**2n,g=gcd(N,D),key=String(N/g)+'/'+String(D/g);if(fKeys.has(key))throw Error('repeated j');fKeys.add(key);
  for(const m of f.models){const [a,b,c]=m.abc.map(BigInt);if(!(0n<a&&a<b&&b<c&&gcd(gcd(a,b),c)===1n)||keys.has(String(m.abc)))throw Error('primitive model');keys.add(String(m.abc));const seen=new Set;
   for(const [x0,y0] of m.marks){const x=BigInt(x0),y=BigInt(y0);if(x<=0n||y<=0n||(a*x+1n)*(b*x+1n)*(c*x+1n)!==y*y||seen.has(x0))throw Error('square');seen.add(x0);marks++;}
   const n=seen.size;counts[n]=(counts[n]||0)+1;
  }}
 if(fKeys.size!==11||keys.size!==25||marks!==69||counts[1]!==14||counts[5]!==11)throw Error('census');
 return {classes:family.length,primitiveTriples:keys.size,markedPairs:marks,distribution:counts,family};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const a=gatherAll(read); console.log(JSON.stringify({classes:a.classes,primitiveTriples:a.primitiveTriples,marks:a.markedPairs,distribution:a.distribution}));
