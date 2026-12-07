const fs=require('node:fs'), assert=require('node:assert/strict'), cr=require('node:crypto');
const D=(function formula(){let d=[];for(const [m,s]of [[2,-1],[16,1]])for(let r=1;r<=Math.floor(277/m);r++)for(let a=1;a<279-m*r;a++)d.push(Array.from({length:m+1},(_,t)=>s*(a+t*r)));for(let j=1;j<140;j++)d.push([-(279-2*j),-(279-j)]);d.push([-278],[-277],Array.from({length:15},(_,i)=>262+i));return d;})();
const index=new Map(D.map((r,i)=>[r.join(','),i+1]));
const all=[], mapping=[];
for(const [m,sign] of [[2,-1],[16,1]]) for(let d=1;d<=Math.floor(278/m);d++) for(let start=1;start+m*d<=279;start++){
  const row=Array.from({length:m+1},(_,i)=>sign*(start+i*d));all.push(row);
  if(row.includes(279)){mapping.push(0);continue;}
  const canonical=row.filter(v=>v!==-279),target=index.get(canonical.join(','));assert(target);mapping.push(target);
}
const text=(n,rows)=>'p cnf '+n+' '+rows.length+'\n'+rows.map(r=>r.join(' ')+' 0\n').join('');
assert.equal(cr.createHash('sha256').update(text(278,D)).digest('hex'),'0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729');
assert.equal(mapping.length,21616);assert.equal(mapping.filter(h=>h===0).length,17);assert.equal(new Set(mapping).size,21600);
const out=process.argv[2];if(out){fs.mkdirSync(out,{recursive:true});fs.writeFileSync(out+'/pure279.cnf',text(279,all));fs.writeFileSync(out+'/canonical-source-rows.json',JSON.stringify(mapping)+'\n');}
console.log(JSON.stringify({variables:279,clauses:all.length,red_triples:all.filter(r=>r.length===3).length,source_rows:21599,satisfied_by_fixed_red279:17,unused_canonical_rows:[21600,21601,21602]}));
