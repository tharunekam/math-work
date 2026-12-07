"use strict";
const {allFirstMinors}=require("./all-first-minors");
const original=require("../sparse-inner-minors").minor;
function check(b,k) {if (!b) throw Error(k);}
function brute(n,b) {
  const value=d=>BigInt(d<b.length?b[d]:d);
  const cell=Array.from({length:n},()=>Array(n).fill(0n));
  const used=new Set(),assignment=[];
  let permanent=0n;
  function visit(i,w) {
    if(i===n) {
      permanent+=w;
      for(let j=0;j<n;j++) cell[j][assignment[j]]+=w/value(Math.abs(j-assignment[j]));
      return;
    }
    for(let j=0;j<n;j++) if(!used.has(j)&&i!==j){
      used.add(j);assignment.push(j);
      visit(i+1,w*value(Math.abs(i-j)));
      assignment.pop();used.delete(j);
    }
  }
  visit(0,1n);
  return {permanent,cell};
}
function smallControls() {
  const stats={profiles:0,ordinary_cells:0,brute_profiles:0,brute_cells:0};
  for(let n=2;n<=10;n++) for(const b of [[0],[0,1],[0,2,1],[0,1,3,2],[0,3,1,2],[0,4,3,2,1]]) {
    if(b.slice(1).some(d=>d>=n))continue;
    const v=allFirstMinors(n,b),o=n<=8?brute(n,b):null;
    check(BigInt(v.permanent)===original(n,b),"ordinary permanent");
    if(o){check(BigInt(v.permanent)===o.permanent,"direct permanent");stats.brute_profiles++;}
    for(const {row:i,column:j,value} of v.first) {
      check(BigInt(value)===original(n,b,i,j),"ordinary deletion");stats.ordinary_cells++;
      if(o){check(BigInt(value)===o.cell[i][j],"direct permutation/cofactor");stats.brute_cells++;}
    }
    stats.profiles++;
  }
  return stats;
}
module.exports={smallControls,brute};
if(require.main===module) console.log(JSON.stringify(smallControls()));
