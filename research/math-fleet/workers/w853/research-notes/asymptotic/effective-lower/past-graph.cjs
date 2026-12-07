function fromInputs(L,io){
const js=io.program, target="const eg=E.get('edge-gram52').context(n,L,refs.gram),layers=[];",replace="const pc=E.get('past-gram').context(n,L,refs.gram),primitive=E.get('past-assignment').primitive;\n let span=0;while((span+1)*(span+2)<=L)span++;\n const eg={layer(i,keys,next,edges){\n   const value=next.map(key=>{\n     const p=primitive(n,span,i,Math.floor(key/(L+1)));\n     if(p<0||p>L/2)throw Error('invalid exact prefix');\n     const z=i===n-1?0:refs.gram.diagTwice[i]*p*p+L*refs.gram.off[i]*p-pc.correct(i,key,p);\n     const a=BigInt(z)*5n,b=BigInt(6*n*n),u=(a<=0n?a/b:(a+b-1n)/b);\n     if(!Number.isSafeInteger(z)||u>=2n**31n||u< -(2n**31n))throw Error('invalid rounding');\n     return Number(u);\n   });const v=new Int32Array(edges.length/3);for(let k=0;k<v.length;k++)v[k]=value[edges[3*k+1]];return v;\n }},layers=[];";
if(js.indexOf(target)<0||js.indexOf(target)!==js.lastIndexOf(target))throw Error('uncertain original Gram implementation');
const gm={exports:{}},cm={exports:{}};Function('module',js.replace(target,replace))(gm);Function('module',io.cellprogram)(cm);
return prove(L,{...io,graph:gm.exports,cell:cm.exports});
}
function prove(L,io) {
 const {runShell}=io.graph, {runtime}=io.cell;
 const U=io.prefix, A=io.assignment, Q=runtime({sources:U.sources,data:{}});
 const pp=io.planes;
 const refs={natural:U.natural,gram:io.gram,log:Q.get('tangent').logBounds,rows:pp.rows.map(r=>({...r,lg:pp.logs}))};
 const cuts=io.cuts, old=io.repairs.find(r=>r.L===L);
 if(!old||old.edge||old.price.kind!=='past-assignment')throw Error('unexpected original coordinate system');
 if(L===40||L===42){if(JSON.stringify(cuts.cuts)!==JSON.stringify(old.cuts))throw Error('same-box comparison failed');}else{const fresh=io.containment.find(r=>r.L===L);if(!fresh)throw Error('missing corrected boxes');cuts.cuts=fresh.cuts;}
 const ff=Q.get('fixed-law52'),groups=Q.get('transposition-panels').groups(51),anchorKeys=[12,10,4,13,11,14],counts=anchorKeys.map(()=>0);
 const anchors=anchorKeys.map(k=>ff.anchor52(U,runtime,io.centers.initial[k],groups));let min=Infinity;
 const bound=f=>{for(let i=0;i<anchors.length;i++){
   const a=ff.evaluate52(anchors[i],f,L);if(a&&a.strict){counts[i]++;min=Math.min(min,a.lower);return a.lower;}
 }return null;};

 const out=runShell(L,A,cuts,refs,io.axes,[],runtime,bound,{visitCap:10000000});
 if(out.failed||out.leaves!==counts.reduce((s,n)=>s+n,0)||(out.leaves&&!(BigInt(min)*256n*2601n>BigInt(L)*10000000n)))throw Error('fixed-law check failed');
 return {...out,anchorKeys,counts};
}
module.exports={fromInputs};
