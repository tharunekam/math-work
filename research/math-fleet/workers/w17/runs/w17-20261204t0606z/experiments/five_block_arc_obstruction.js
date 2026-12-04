
// All boundary arcs of every cyclic arrangement preserving the five named
// contiguous blocks are contained in the tested mask/pivot superset:
// outside the pivot block, at most the start block can be partially included.
function verifyFiveBlockArcObstruction() {
  const a=[2,19,16,7,23,8,17,20,44,45,45,45,48,46,8,7], S=400;
  const groups=[7,56,192,16128,49152];
  function adj(i,j){
    if(i<8&&j<8)return [3,4,5].includes((j-i+8)%8);
    if(i<8)return (i<3?[0,3]:i<6?[1,4]:[2,5]).includes(j-8);
    if(j<8)return adj(j,i);
    const t=i-8,u=j-8;
    if(t<6&&u<6)return (t+1)%6===u||(u+1)%6===t;
    if(t===6)return [0,2,4,7].includes(u);
    if(t===7)return [1,3,5,6].includes(u);
    return adj(j,i);
  }
  const N=Array.from({length:16},(_,i)=>a.reduce((s,_,j)=>s|(adj(i,j)?1<<j:0),0));
  const edges=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(adj(i,j))edges.push([i,j]);
  const mass=m=>a.reduce((s,x,i)=>s+((m>>i&1)?x:0),0);
  const energy=b=>edges.reduce((s,[i,j])=>s+2*b[i]*b[j],0);
  let alpha=0,independentCount=0,candidateCount=0,feasible=0,best=Infinity,win=null;
  const independent=new Uint8Array(65536);independent[0]=1;
  for(let I=0;I<65536;I++){
    if(I){let b=I&-I,i=31-Math.clz32(b),r=I^b;independent[I]=independent[r]&&!(r&N[i]);}
    if(independent[I]){alpha=Math.max(alpha,mass(I));independentCount++;}
    for(let j=0;j<16;j++){
      if(I>>j&1)continue;
      const pivotBlock=groups.find(g=>g>>j&1);
      if(groups.filter(g=>g!==pivotBlock&&(I&g)!==0&&(I&g)!==g).length>1)continue;
      candidateCount++;const X=mass(I),r=S/2-X;
      if(r<0||r>a[j])continue;
      feasible++;
      const cost=energy(a.map((x,i)=>(I>>i&1)?x:i===j?r:0));
      if(cost<best){best=cost;win={I,j,r,X};}
    }
  }
  const witness=27197, complement=65535^witness;
  const maskEnergy=m=>energy(a.map((x,i)=>(m>>i&1)?x:0));
  const denominator=S*S;
  if(25*best<=denominator || 5*alpha>=2*S || 2*mass(255)>S || mass(38144)>mass(27136))throw new Error("Obstruction verification failed");
  if(mass(witness)!==S/2 || 25*maskEnergy(witness)>denominator || 25*(maskEnergy(witness)+maskEnergy(complement))>=2*denominator)throw new Error("Unrestricted rescue failed");
  return {scope:"Five specified contiguous blocks, all cyclic block orders and internal permutations; strategy obstruction, not an H1 counterexample.",
    a,S,groups,edgeCount:edges.length,independentCount,alpha,core:mass(255),A:mass(38144),B:mass(27136),wholeQ:energy(a),denominator,
    candidateCount,feasible,minimumNumerator:best,winner:win,
    unrestricted:{mask:witness,mass:mass(witness),Q:maskEnergy(witness),complementQ:maskEnergy(complement),pairedQ:maskEnergy(witness)+maskEnergy(complement)}};
}
if (typeof module !== 'undefined') module.exports={verifyFiveBlockArcObstruction};
if (typeof require !== 'undefined' && require.main===module)console.log(JSON.stringify(verifyFiveBlockArcObstruction(),null,2));
