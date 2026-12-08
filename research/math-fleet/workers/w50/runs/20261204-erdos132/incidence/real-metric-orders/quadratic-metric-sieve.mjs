function quadraticFieldScreen(limit) {
 const squarefree=n=>{for(let j=2;j*j<=Math.abs(n);j++)if(n%(j*j)===0)return false;return true};
 const mod=(n,m)=>((n%m)+m)%m;
 const fundamental=d=>mod(d,4)===1?squarefree(d):
   d%4===0&&[2,3].includes(mod(d/4,4))&&squarefree(d/4);
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
 function symbol(d,p){if(d%p===0)return 0;if(p===2)return [1,7].includes(mod(d,8))?1:-1;return mod(d,3)===1?1:-1}
 const counts={fields:0,initialSigned:0,additionalDyadic:0,additionalTernary:0,stillPossible:0};
 const small=[],firstDyadic=[],firstTernary=[],newlyCovered=[];let tuples=0;
 for(let x=2;x<=limit;x++){
   if(!squarefree(x))continue;counts.fields++;
   const Delta=mod(x,4)===1?x:4*x,candidates=[];
   for(let i=1;i*i<=Delta;i++){
     if(Delta%i!==0)continue;const d=-i,e=-Delta/i;
     if(gcd(d,e)!==1||!fundamental(d)||!fundamental(e))continue;
     const inert2=symbol(d,2)===-1&&symbol(e,2)!==1||symbol(e,2)===-1&&symbol(d,2)!==1;
     const inert3=symbol(d,3)===-1&&symbol(e,3)!==1||symbol(e,3)===-1&&symbol(d,3)!==1;
     candidates.push({d,e,inert2,inert3,cubic:d===-3||e===-3});
   }tuples+=candidates.length;
   if(!candidates.length){counts.initialSigned++;continue}
   const dyadic=candidates.filter(c=>!c.inert2);
   if(!dyadic.length){counts.additionalDyadic++;if(firstDyadic.length<12)firstDyadic.push(x);continue}
   const after=dyadic.filter(c=>!c.inert3);
   if(!after.length && dyadic.some(c=>c.cubic))newlyCovered.push(x);
   if(!after.length){counts.additionalTernary++;if(firstTernary.length<12)firstTernary.push(x);continue}
   counts.stillPossible++;if(x<=100)small.push({x,Delta,pairs:after.map(c=>[c.d,c.e])});
 }
 return {limit,counts,unramifiedCMcandidates:tuples,firstDyadic,firstTernary,newlyCoveredAfterEquilateralTernaryTheorem:newlyCovered,residualBelow101:small}
}
console.log(JSON.stringify(quadraticFieldScreen(10000),null,2));
