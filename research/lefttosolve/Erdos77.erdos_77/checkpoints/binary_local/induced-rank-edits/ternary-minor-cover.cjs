// Recheck a 13-minor cover for all diagonal completions of P(17) over F_3.
"use strict";
const orders = [[0,195],[2,85],[2,195],[0,39],[0,77],[0,27],[2,39],[2,141],[0,29],[2,75],[2,71],[0,113],[2,15]];
const powers = Array.from({length:12}, (_,i)=>3**i);
const residues = new Set([1,2,4,8,9,13,15,16]);
function entry(i,j) { return Number(residues.has((17+i-j)%17)); }

function nonzeroDeterminant(base,word) {
  const matrix=base.slice(), n=13;
  for(let i=0;i<9;i++) {matrix[n*i+i]=word%3; word=Math.floor(word/3);}
  for(let col=0;col<n;col++) {
    let pivot=col;
    while(pivot<n && matrix[n*pivot+col]===0) pivot++;
    if(pivot===n) return false;
    if(pivot!==col) for(let j=col;j<n;j++) {
      [matrix[n*col+j],matrix[n*pivot+j]]=[matrix[n*pivot+j],matrix[n*col+j]];
    }
    const inv=matrix[n*col+col]; // The nonzero elements of F_3 are self-inverse.
    for(let i=col+1;i<n;i++) {
      const factor=matrix[n*i+col]*inv%3;
      if(factor===0)continue;
      for(let j=col;j<n;j++) matrix[n*i+j]=(matrix[n*i+j]+6-factor*matrix[n*col+j])%3;
    }
  }
  return true;
}

let survivors=Array.from({length:powers[11]},(_,v)=>v);
const checks=[];
for(const [offset,mask] of orders) {
  const fixed=Array.from({length:9},(_,i)=>(offset+i)%17);
  const outside=Array.from({length:8},(_,i)=>(offset+9+i)%17);
  const selected=fixed.concat(outside.filter((_,i)=>(mask>>i)&1));
  const rejected=fixed.concat(outside.filter((_,i)=>!((mask>>i)&1)));
  if(selected.length!==13 || rejected.length!==13) throw Error("wrong minor size");
  const base=Uint8Array.from(selected.flatMap(i=>rejected.map(j=>entry(i,j))));
  const cache=new Int8Array(powers[9]).fill(-1);
  const previous=survivors.length;
  survivors=survivors.filter(code=>{
    const word=Math.floor(code/powers[offset])%powers[9];
    if(cache[word]<0) cache[word]=Number(nonzeroDeterminant(base,word));
    return !cache[word];
  });
  checks.push({offset,mask,rows:selected,columns:rejected,before:previous,after:survivors.length});
}
if(survivors.length)throw Error("uncovered completion");
console.log(JSON.stringify({field:3,paleyOrder:17,rankLower:13,diagonalWordsChecked:powers[11],freeEntries:6,coveredFullDiagonals:powers[11]*3**6,certificates:checks},null,2));
