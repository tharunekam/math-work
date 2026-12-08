function verifyAll(result){
 const {low,high,rows,certificates}=result,known=new Set;
 function trial(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true}
 function power(a,k,n){const mod=BigInt(n),g=BigInt(a);let r=1n;for(const b of k.toString(2)){r=r*r%mod;if(b==="1")r=r*g%mod}return r}
 for(const [n,g,ps] of certificates){if(known.has(n)||!Number.isSafeInteger(n)||n<2)throw Error("duplicate or invalid node");
   if(!g){if(n>10000||ps.length||!trial(n))throw Error("leaf")}
   else {if(g<2||g>=n||!ps.every(p=>known.has(p))||ps.reduce((v,p)=>v*BigInt(p),1n)!==BigInt(n)-1n)throw Error("Lucas predecessor");
     if(power(g,n-1,n)!==1n||[...new Set(ps)].some(q=>power(g,(n-1)/q,n)===1n))throw Error("Lucas order") }known.add(n)}
 const F=[0n,1n];while(F.at(-1) <= 2n*BigInt(high)) F.push(F.at(-1)+F.at(-2));
 const fiber=new Map();
 for(let i=2;i<F.length;i++)for(let j=2;j<F.length;j++){const a=F[i],b=F[j],v=a+b*b;if(v>2n*BigInt(high)||!(a%2n||b%2n))continue;const h=Number(v);if(!fiber.has(h))fiber.set(h,[]);fiber.get(h).push([i,j])}
 const hList=[...fiber.keys()].sort((a,b)=>a-b),fib=[0n,1n];while(fib.at(-1)<=(BigInt(high)+1n)**2n)fib.push(fib.at(-1)+fib.at(-2));
 let pos=0,inputs=0,max=0;const gapCounts=[0,0,0,0],unique=new Set(),firstAtMax=[];
 for(let root=low;root<=high;root++){if(!trial(root))continue;
   const row=rows[pos++];if(!row||row[0]!==root)throw Error("root coverage");
   const H=hList.filter(h=>h<=2*root);if(row[1].length!==H.length)throw Error("offset coverage length");
   const M=BigInt(root),C=M*M;
   for(let k=0;k<H.length;k++){const h=H[k],w=row[1][k],pSet=new Set(),sSet=new Set(),tSet=new Set();let adjacent=0;
     if(w.length!==4||w[0]!==h)throw Error("wrong input or multiplicity");inputs++;
     for(const [s,t] of w.slice(1)){
       if(!Number.isInteger(s)||!Number.isInteger(t)||s<2||t<2||s>=fib.length||t>=fib.length)throw Error("index");
       if(fiber.get(h).some(([i,j])=>i===s||j===t)||sSet.has(s)||tSet.has(t))throw Error("original or replacement index collision");
       const a=fib[s],b=fib[t],P=C+BigInt(h)-a-b*b;
       if(P>=C||P<=2n||P%2n!==1n||!(a%2n||b%2n)||!known.has(Number(P))||pSet.has(Number(P)))throw Error("prime, parity or square bound");
       if(P>(M-1n)**2n)adjacent++;
       const dist=Number(C-P); if(dist>max){max=dist;firstAtMax.splice(0,firstAtMax.length,root,h,s,t,Number(P))}
       sSet.add(s);tSet.add(t);pSet.add(Number(P));unique.add(Number(P));
     }gapCounts[adjacent]++;
   }
 }
 if(pos!==rows.length||result.root_count!==pos||result.inputs!==inputs||result.witnesses!==inputs*3||result.max_retreat!==max||String(result.preceding_gap_counts)!==String(gapCounts))throw Error("metadata mismatch");
 return {low,high,root_count:pos,all_distinct_eligible_inputs:inputs,witnesses:3*inputs,distinct_witness_primes:unique.size,certified_nodes:known.size,max_distance:max,first_at_max:firstAtMax,triple_witnesses_in_preceding_gap:gapCounts,exit:0}
}
module.exports={verifyAll};
if(require.main===module)console.log(JSON.stringify(verifyAll(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")))));
