const {fastEnumerateHalf} = require("../enumerate-free-halves.cjs");
const capacities = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];

function sparseMatchingProof(left, goal, queryAll=false) {
  const options=[[21,14],[19,15],[18,16],[16,17]];
  const bit=(w,i)=>i>=0 && i<45 && Math.floor(w/2**i)%2===1;
  const open=[];
  for(let j=0;j<21;j++) {
    const i=45+j;
    let blocked=false;
    for(let d=j+1;3*d<=i;d++) if(bit(left,i-d)&&bit(left,i-2*d)&&bit(left,i-3*d)){blocked=true;break;}
    if(!blocked) open.push(j);
  }
  const certs=[];
  for(const [length,tail] of options) {
    const live=open.filter(j=>j<length),budget=goal-tail,need=live.length-budget;
    if (budget<0 || live.length>2*budget) continue;
    if (need<=0) {const c={length,tail,open:live,pairs:[]};if(!queryAll)return c;certs.push(c);continue;}
    const edges=[];
    for(const i of live) for(const j of live) if(j>i) {
      const d=j-i,x=45+i;
      if(bit(left,x-d)&&bit(left,x-2*d))edges.push([i,j]);
    }
    function choose(i,used,pairs) {
      if(pairs.length===need)return pairs.slice();
      for(let at=i;at<edges.length;at++) {
        const [a,b]=edges[at],mask=(1<<a)|(1<<b);
        if(used&mask)continue;
        pairs.push(edges[at]);
        const found=choose(at+1,used|mask,pairs);if(found)return found;
        pairs.pop();
      }
      return null;
    }
    const pairs=choose(0,0,[]);
    if(pairs){const c={length,tail,open:live,pairs};if(!queryAll)return c;certs.push(c);}
  }
  return queryAll?certs:null;
}

function count(rank,goal) {
  let all=0,plain=0,covered=0;
  const newSizes={};
  fastEnumerateHalf(45,rank,capacities,word=>{
    all++;
    const cs=sparseMatchingProof(word,goal,true);
    if(!cs.length)return;
    covered++;
    const shortest=Math.min(...cs.map(c=>c.pairs.length));
    if(!shortest){plain++;return;}
    newSizes[shortest]=(newSizes[shortest]||0)+1;
  });
  return {rank,target:goal,words:all,plain,with_pairs:covered,newly_matched:covered-plain,new_matching_sizes:newSizes};
}
if (require.main===module) {
  const [rank,goal]=process.argv.slice(2).map(Number);
  if(![rank,goal].every(Number.isInteger))throw Error("Usage: node match-prefix.cjs LEFT_RANK RIGHT_BOUND");
  console.log(JSON.stringify(count(rank,goal),null,2));
}
module.exports={sparseMatchingProof,count};
