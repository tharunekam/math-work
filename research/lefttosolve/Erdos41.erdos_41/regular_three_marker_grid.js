"use strict";

function check(q) {
  const residue=new Set();
  for(let i=1;i<q;i++)residue.add(i*i%q);
  const edges=[];
  for(const x of residue)for(let a=1;a<q;a++)if(!residue.has(a)){
    edges.push([x,(x+a)%q,x*a%q]);
  }
  const words=edges.map(row=>row.reduce((t,v,k)=>t+4n**BigInt(3*v+k),0n));
  const triples=new Set();
  for(let i=0;i<words.length;i++)for(let j=i;j<words.length;j++)for(let k=j;k<words.length;k++){
    const sum=words[i]+words[j]+words[k];
    if(triples.has(sum))throw Error("repeated integer sum at field order "+q);
    triples.add(sum);
  }
  return {q,words:words.length,distinct_unordered_triple_sums:triples.size};
}

function verify(){return [3,5,7,11,13,17,19,23].map(check);}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
