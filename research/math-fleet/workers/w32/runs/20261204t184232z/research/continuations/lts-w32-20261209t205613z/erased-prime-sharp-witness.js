// Exact witness: a common split prime in the ERASED modulus can occur,
// and the extra determinant power is attained.
function witness(){
 const L=5n,ds=[[2n,1n],[4n,27n],[1n,13n]],pins=[[1n,938n],[7n,941n],[13n,1019n]],vs=[[0n,0n],[1n,6898n]],Q=12665n;
 const N=([x,y])=>x*x+y*y,sub=([x,y],[u,v])=>[x-u,y-v],det=([x,y],[u,v])=>x*v-y*u;
 const assert=(h,m)=>{if(!h)throw Error(m);};
 const sides=[[0,1],[0,2],[1,2]],pairs=[[0,1],[0,2],[1,2]];
 const determinants=pairs.map(([i,j])=>det(ds[i],ds[j]));
 for(let d of determinants)assert(d%25n===0n&&d%125n!==0n,"sharp extra power");
 for(let i=0;i<3;i++){assert(pins[i].some(x=>x%5n!==0n),"primitive pin");assert(det(ds[i],sub(pins[sides[i][1]],pins[sides[i][0]]))===0n,"side direction");}
 const targets=vs.map(v=>{let b=v.map(x=>L*x),out=[b];for(let i=0;i<3;i++){let d=ds[i],a=pins[sides[i][0]],num=2n*det(d,sub(a,b)),n=N(d);assert(num%n===0n,"reflection integral");let c=[b[0]-num/n*d[1],b[1]+num/n*d[0]];assert(c.every(x=>x%L===0n),"erased target");for(let j of sides[i])assert(N(sub(pins[j],b))===N(sub(pins[j],c)),"distance reflection");out.push(c);}assert(new Set(out.map(z=>z.join(","))).size===4,"distinct cluster");return out;});
 assert(N(sub(vs[0],vs[1]))%Q===0n,"orientation-sensitive norm");
 const all=targets.flat();assert(new Set([...pins,...all].map(z=>z.join(","))).size===pins.length+all.length,"disjoint");
 const labels=[...new Set(pins.flatMap(a=>all.map(b=>N(sub(a,b)).toString())))].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0);
 return {L,ds,pins,vs,Q,determinants,targets,completeMixedLabels:labels,completeMixedCount:labels.length};
}

console.log(JSON.stringify(witness(),(_,x)=>typeof x==='bigint'?x.toString():x,2));
