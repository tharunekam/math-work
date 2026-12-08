"use strict";
/** If a physical bound ever fails, reconstruct an actual violating right
 * set from board coordinates before recording the failed prefix. */
function counterexample(leftWord,goal) {
  const on=new Uint8Array(90),right=[];
  for(let j=0;j<45;j++)on[j]=Math.floor(leftWord/2**j)%2;
  function extendsAP(j){for(let d=1;3*d<=j;d++)if(on[j-d]&&on[j-2*d]&&on[j-3*d])return true;return false;}
  for(let j=0;j<45;j++)if(on[j]&&extendsAP(j))throw Error("reported input left half was invalid");
  const choices=[];for(let j=45;j<90;j++)if(!extendsAP(j))choices.push(j);
  function find(from,need){
    if(need===0)return true;
    for(let i=from;i+need<=choices.length;i++){
      const j=choices[i];if(extendsAP(j))continue;
      on[j]=1;right.push(j);
      if(find(i+1,need-1))return true;
      right.pop();on[j]=0;
    }
    return false;
  }
  if(!find(0,goal+1))throw Error("omission search disagreed with the independent physical subset search at "+leftWord);
  for(let j=0;j<90;j++)if(on[j]&&extendsAP(j))throw Error("purported counterexample contains an AP");
  return {leftWord,goal,left:Array.from({length:45},(_,j)=>j).filter(j=>on[j]),right};
}
module.exports={counterexample};