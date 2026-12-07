"use strict";
// Direct, unfiltered Hall search over the actual cyclic progressions.
const PRIME = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function run(modulus, width) {
  const masks = PRIME.map(p => Array.from({length:modulus}, (_,a) => {
    let bits=0n;
    for (let j=0; j<Math.floor(width/p);j++)
      bits |= 1n << BigInt((a+j*p)%modulus);
    return bits;
  }));
  function under(bits, k) {
    for(let i=0;i<k;i++) {
      if(bits===0n)return true;
      bits &= bits-1n;
    }
    return false;
  }
  if (Math.floor(width/59)!==1 || masks.flat().some(m=>m===0n))
    throw Error("this reduction requires nonempty rows and a singleton last row");
  const cases=[],contested=[],witnesses=[];
  let totalNodes=0,totalJoins=0;
  for(let k=2;k<=PRIME.length;k++) {
    let nodes=0,joins=0,seeds=0;
    for(let z=0;z+k<=PRIME.length;z++) {
      const initial=masks[z][0];
      if(!under(initial,k))continue;
      seeds++;
      const path=[[PRIME[z],0]];
      function visit(i,need,support) {
        if(need===0) {
          const sites=Array.from({length:modulus},(_,x)=>x).filter(x=>support&(1n<<BigInt(x)));
          const start=sites[0];
          const chosen=[...path,[59,start]];
          for(const [p,a] of chosen)for(let j=0;j<Math.floor(width/p);j++) {
            if(!sites.includes((a+j*p)%modulus))throw Error("witness omitted a site");
          }
          if(sites.length>=k || new Set(chosen.map(p=>p[0])).size!==k)throw Error("bad witness");
          witnesses.push({k,sites,chosen});
          return true;
        }
        if (i+need>PRIME.length-1)return false;
        nodes++;
        if(visit(i+1,need,support))return true;
        for(let a=0;a<modulus;a++) {
          joins++;
          const next=support|masks[i][a];
          if(!under(next,k))continue;
          path.push([PRIME[i],a]);
          if(visit(i+1,need-1,next))return true;
          path.pop();
        }
        return false;
      }
      const previous=nodes;
      if(visit(z+1,k-2,initial)) {
        contested.push([k,PRIME[z]]);
        break;
      }
      cases.push({k,p:PRIME[z],nodes:nodes-previous});
    }
    totalNodes+=nodes;
    totalJoins+=joins;
    if(witnesses.length)break;
  }
  return {modulus,width,totalNodes,totalJoins,nontrivialSeeds:cases.length,contested,witnesses,cases};
}
const records=[[75,111],[75,110],[74,111],[75,112]].map(([m,w])=>run(m,w));
if(records[0].witnesses.length || records[0].totalNodes!==3438 ||
    records[0].totalJoins!==257850 || records[0].nontrivialSeeds!==40 ||
    !records[1].witnesses.length || !records[2].witnesses.length || records[3].witnesses.length)
  throw Error("replay or positive control disagrees");
console.log(JSON.stringify(records,null,2));
