function verifyBlocked(art){let seen=new Set,all=new Set;
 function isPrime(q){if(q<2)return false;for(let j=2;j*j<=q;j++)if(q%j===0)return false;return true}
 function fibPairs(q,T){const f=[];let a=0,b=1;for(let i=0;i<T;i++){f.push(a);[a,b]=[b,(a+b)%q]}if(a||b!==1)throw Error("period");return f}
 const C=BigInt(art.fixed_crt),M=BigInt(art.fixed_modulus),P=art.index_period;for(const row of art.rows){const m=BigInt(row.m),A=BigInt(row.a),ps=row.classes.map(a=>a[0]);if(ps.reduce((u,q)=>u*BigInt(q),1n)!==m||M%m)throw Error("modulus");const fib=ps.map(q=>fibPairs(q,P));
 for(let j=0;j<ps.length;j++){const [q,r]=row.classes[j];if(!isPrime(q)||Number(A%BigInt(q))!==r)throw Error("prime")}
 let cnt=0;for(let t=0;t<P;t++){const residues=ps.map((q,j)=>{let p=BigInt(q);return Number((A-BigInt(fib[j][t])**2n)%p+p)%q});if(!residues.includes(0))throw Error("uncovered square index");
 for(const p of ps)if(ps.every((q,j)=>p%q===residues[j]))throw Error("equality prime");cnt++}
 for(let s=0;s<P;s++)if(ps.every((q,j)=>{const p=BigInt(q);return (C*C+11n-BigInt(fib[j][s])-A)%p===0n})){seen.add(s);all.add(row.index)}}
 const residues=[...seen].sort((a,b)=>a-b);if(residues.join()!==art.ordinary_residues.join())throw Error("wrong ordinary list");return {period:P,forbidden_ordinary_indices:residues,replayed_missing_classes:[...all],exit:0}
}
if(require.main===module)console.log(JSON.stringify(verifyBlocked(require('./restricted-roots.json'))));
