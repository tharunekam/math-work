import {readFileSync} from "node:fs";

function verifyPiece(data) {
  if(data.cutoff!==139||data.length!==414||data.profile.length!==4)throw Error("incorrect partial target");
  const primes=[];
  for(let p=2;p<=139;p++){if(primes.every(q=>p%q!==0))primes.push(p);}
  if(data.profile[0]!==0||data.profile.some((r,i)=>!Number.isInteger(r)||r<0||r>=primes[i]))throw Error("invalid fixed residue");
  const proof={splits:0,leaves:0,arms:0,least_margin:null,max_weight:0,weighted_sites:0};
  function verify(node, fixed) {
    if(node.prime !== undefined){
      const p=node.prime;
      if(!primes.includes(p)||fixed.has(p)||node.children.length!==p)throw Error("incomplete residue disjunction");
      proof.splits++;proof.arms+=p;
      node.children.forEach((child,residue)=>verify(child,new Map([...fixed,[p,residue]])));
      return;
    }
    if(node.type!=="weights"||!node.sites.length)throw Error("missing weighted obstruction");
    const used=new Set(),costs=new Map(primes.filter(p=>!fixed.has(p)).map(p=>[p,Array(p).fill(0n)]));
    let total=0n;
    for(const [site,weight] of node.sites){
      if(!Number.isSafeInteger(site)||site<1||site>data.length||used.has(site)||!Number.isSafeInteger(weight)||weight<=0)throw Error("invalid positive weight");
      if([...fixed].some(([p,r])=>site%p===r))throw Error("weighted site already covered");
      used.add(site);total+=BigInt(weight);proof.max_weight=Math.max(proof.max_weight,weight);
      for(const [p,bins] of costs)bins[site%p]+=BigInt(weight);
    }
    let capacity=0n;
    for(const bins of costs.values())capacity+=bins.reduce((a,b)=>a>b?a:b);
    if(total<=capacity)throw Error("nonpositive mass gap");
    const margin=Number(total-capacity);
    proof.least_margin=Math.min(proof.least_margin??margin,margin);
    proof.weighted_sites+=used.size;proof.leaves++;
  }
  verify(data.tree,new Map(data.profile.map((r,i)=>[primes[i],r])));
  if(proof.leaves!==1+proof.arms-proof.splits)throw Error("invalid rooted proof tree count");
  return {cutoff:data.cutoff,length:data.length,fixed_residues:data.profile,proof,complete_profile:false};
}

const result=verifyPiece(JSON.parse(readFileSync(process.argv[2])));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
