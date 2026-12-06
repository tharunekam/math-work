function allFourSpeedCandidates() {
  const limit=256, mask=(1n<<257n)-1n, gates=Array.from({length:65},(_,i)=>(1n<<BigInt(4*i+1))-1n);
  const bases=new Map([[0,1n]]);
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function extend(bit,step) {for(let s=step;s<=limit;s*=2)bit=(bit|(bit<<BigInt(s)))&mask;return bit;}
  function semi(a,b=0,c=0) {
    const key=a+65*b+65*65*c;
    if(!bases.has(key))bases.set(key,c?extend(semi(a,b),c):b?extend(semi(a),b):extend(1n,a));
    return bases.get(key);
  }
  const result=[],bySize=[0,0,0,0];
  for(let a=1;a<=61;a++)for(let b=a+1;b<=62;b++)for(let c=b+1;c<=63;c++)for(let d=c+1;d<=64;d++){
   if(gcd(gcd(a,b),gcd(c,d))!==1)continue;
   const v=[a,b,c,d], all=extend(semi(a,b,c),d), outs=v.map(x=>all<<BigInt(x));
   let ok=true;
   for(let i=0;i<4;i++) {
    const outside=outs.filter((_,j)=>j!==i).reduce((x,y)=>x|y,0n);
    if(!(semi(v[i])&gates[v[i]]&outside)){ok=false;break;}
   }
   if(!ok){bySize[1]++;continue;}
   for(let i=0;i<4&&ok;i++)for(let j=i+1;j<4&&ok;j++){
    const other=outs.filter((_,k)=>k!==i&&k!==j);
    if(!(semi(v[i],v[j])&gates[v[j]]&(other[0]|other[1])))ok=false;
   }
   if(!ok){bySize[2]++;continue;}
   for(let i=0;i<4&&ok;i++){
    const t=v.filter((_,j)=>i!==j);
    if(!(semi(...t)&gates[t[2]]&outs[i]))ok=false;
   }
   if(!ok){bySize[3]++;continue;}
   result.push(v);
  }
  return {result,bySize};
}
function hasAlternate(v,k,expected){
 const ways=[];
 function visit(i,left,parts) {
  if(i===v.length){if(!left&&parts.some((x,j)=>x!==expected[j]))ways.push(1);return;}
  for(let x=0; x*v[i]<=left && !ways.length;x++)visit(i+1,left-x*v[i],[...parts,x]);
 }
 visit(0,k,[]);return ways.length>0;
}
function atomicPairFilter(v) {
 const atoms=v.map((x,i)=>!hasAlternate(v,x,v.map((_,j)=>Number(i===j))));
 for(let i=0;i<v.length;i++)if(atoms[i])for(let j=i+1;j<v.length;j++)if(atoms[j]){
   const exp=v.map((_,k)=>Number(k===i||k===j));
   if(!hasAlternate(v,v[i]+v[j],exp))return false;
 }
 return true;
}
module.exports={allFourSpeedCandidates,atomicPairFilter};
if(require.main===module){
const all=allFourSpeedCandidates();
const spectra=all.result.filter(atomicPairFilter);
if(process.argv.includes("--list")) {
  for(const v of spectra) console.log(v.join(","));
} else {
  console.log(JSON.stringify({allSubsets:635376,primitiveSubsets:all.bySize.reduce((a,b)=>a+b,0)+all.result.length,
    rejected:all.bySize.slice(1),afterSubsets:all.result.length,afterDistinctAtoms:spectra.length,
    byMinimum:Array.from({length:64},(_,i)=>spectra.filter(v=>v[0]===i+1).length)},null,2));
}
}
