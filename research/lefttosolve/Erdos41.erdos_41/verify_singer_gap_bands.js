'use strict';
function verify(record){
 const {row,complete}=record,pairs=[],triple=new Set(),hit=new Uint8Array(complete+2);
 for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++){
   pairs.push(row[i]+row[j]);for(let k=0;k<=j;k++){const s=row[i]+row[j]+row[k];if(triple.has(s))throw Error('triple collision');triple.add(s)}
 }
 for(const s of pairs)for(const t of pairs){const d=s-t;if(d>=0&&d<hit.length)hit[d]=1}
 const first=hit.indexOf(0);if(first!==complete+1)throw Error('band mismatch: '+first);
 return {q:record.q,sites:row.length,height:row.at(-1),distinct_triples:triple.size,complete,first_missing:first};
}
if(typeof module!=='undefined'){
 module.exports={verify};if(require.main===module){
 const data=require('./receipts/singer-exact-gap-bands.json');console.log(JSON.stringify(data.rows.map(verify),null,2));
}}
