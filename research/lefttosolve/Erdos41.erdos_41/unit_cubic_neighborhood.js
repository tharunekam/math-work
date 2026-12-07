'use strict';
// Enumerate exact substitutions of nonzero sites in a zero-anchored unit-cubic row.
function neighbors(reference,erase,first=1,last=reference.length-erase){
 const cap=reference.length**3,counts={seeds:0,nodes:0,valid:0},witness=[];
 function checkSeed(indices){
  const omit=new Set(indices),forbidden=new Set(indices.map(i=>reference[i])),old=reference.filter((_,i)=>!omit.has(i));
  const pair=[],tri=new Uint8Array(3*cap+1);
  for(let i=0;i<old.length;i++)for(let j=0;j<=i;j++){
   pair.push(old[i]+old[j]);for(let k=0;k<=j;k++){const s=old[i]+old[j]+old[k];if(tri[s])throw Error('non-B3 seed');tri[s]=1}
  }
  function legal(x){
   if(tri[3*x])return false;
   for(const a of old)if(tri[2*x+a])return false;
   for(const s of pair)if(tri[x+s])return false;
   return true;
  }
  function grow(lo,need){
   counts.nodes++;
   let upper=cap;
   for(let rank=1;rank<=reference.length;rank++){
    const oldCount=old.reduce((n,a)=>n+(a<=rank**3),0);
    if(oldCount<rank){upper=rank**3;break;}
   }
   for(let x=lo;x<=upper;x++){
    if(forbidden.has(x)||!legal(x))continue;
    if(need===1){
     const row=[...old,x].sort((a,b)=>a-b);
     if(row.some((a,i)=>a>(i+1)**3))continue;
     counts.valid++;witness.push(row);
    }else{
     const prior=pair.length,add=[3*x];
     for(const a of old){add.push(2*x+a);pair.push(x+a)}
     for(let j=0;j<prior;j++)add.push(x+pair[j]);
     pair.push(2*x);for(const s of add)tri[s]=1;old.push(x);grow(x+1,need-1);
     old.pop();pair.length=prior;for(const s of add)tri[s]=0;
    }
   }
  }
  counts.seeds++;grow(1,erase);
 }
 function starts(indices,lo){
  if(indices.length===erase){checkSeed(indices);return;}
  const hi=indices.length===0?Math.min(reference.length-erase,last):reference.length-(erase-indices.length);
  for(let i=lo;i<=hi;i++)starts([...indices,i],i+1);
 }
 starts([],first);return {counts,witness};
}
if(typeof module!=='undefined'){module.exports={neighbors};if(require.main===module){const [a,e,f,l]=process.argv.slice(2);console.log(JSON.stringify(neighbors(a.split(',').map(Number),+e,f===undefined?1:+f,l===undefined?undefined:+l)));}}
