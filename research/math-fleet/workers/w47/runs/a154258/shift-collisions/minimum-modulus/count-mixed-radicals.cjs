function oddSupports(cap,minCount=10) {
 const first=[3,5,7,11,13,17,19,23,29,31,37,41,43];
 const maxPrime=Math.floor(cap/first.slice(0,minCount-1).reduce((a,b)=>a*b,1));
 const sieve=new Uint8Array(maxPrime+1),ps=[];for(let p=2;p<=maxPrime;p++)if(!sieve[p]){if(p>2)ps.push(p);for(let j=p*p;j<=maxPrime;j+=p)sieve[j]=1}
 const kernels=[];function walk(j,m,rows){if(rows.length>=minCount)kernels.push({m,ps:[...rows]});for(let i=j;i<ps.length;i++){let x=m*ps[i];for(let d=1;d<minCount-rows.length;d++){if(i+d>=ps.length){x=Infinity;break}x*=ps[i+d];if(x>cap)break}if(x>cap)break;rows.push(ps[i]);walk(i+1,m*ps[i],rows);rows.pop()}}
 walk(0,1,[]);return kernels;
}

const supports=oddSupports(23329213966905);
console.log(JSON.stringify(supports.reduce((counts,x)=>{counts[x.ps.length]=(counts[x.ps.length]||0)+1;return counts},{})));
