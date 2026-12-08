// Exact integer replay of the cofactor projection and ambient lift.
// Run with node verify-ambient-cofactor.mjs. A common denominator e stores
// each input and child coordinate, so every equality is checked in Z.
let seed=6108453;
const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const abs=x=>x<0n?-x:x;
const det=M=>M.length===0?1n:M[0].reduce((v,c,j)=>v+(j%2?-1n:1n)*c*
    det(M.slice(1).map(row=>row.filter((_,k)=>k!==j))),0n);
const dot=(x,y)=>x.reduce((a,b,i)=>a+b*y[i],0n);
const colSets=(d,k)=>{const out=[]; const rec=(p,a)=>{if(a.length===k){out.push(a);return}
    for(let j=p;j<=d-k+a.length;j++)rec(j+1,[...a,j])};rec(0,[]);return out};
const nearest=(a,e)=>a<0n?-nearest(-a,e):(2n*a+e)/(2n*e);
const fact=n=>n===0?1n:BigInt(n)*fact(n-1);
const must=(b,m)=>{if(!b)throw Error(m)};
const counts={dimensions:[0,0,0,0,0,0],trials:0,steps:0,negative_original_pivots:0,
    off_subspace_original_nearest_vectors:0,nonzero_scalar_residuals:0,exact_ambient_lifts:0};
let maxg=0n,maxv=0n;
for(let d=1;d<=5;d++)for(let degree of [2,3])for(let trial=0;trial<28;trial++){
    const s=BigInt(degree),e=BigInt(37+2*rng(25));
    let orig=Array.from({length:d},()=>BigInt(rng(300)-150));
    let A=[],u=orig;
    for(let r=0;r<d;r++){
        const J=colSets(d,r+1);
        let k,B,C,M,g;
        for(let tries=0;;tries++){
            must(tries<200,'cannot find independent row');
            k=Array.from({length:d},()=>BigInt(rng(9)-4));B=[k,...A];
            C=J.find(cols=>det(B.map(row=>cols.map(j=>row[j])))!==0n);
            if(C){M=B.map(row=>C.map(j=>row[j]));g=det(M);break}
        }
        let v=Array(d).fill(0n);
        for(let j=0;j<C.length;j++)v[C[j]]=(j%2?-1n:1n)*
            det(M.slice(1).map(row=>row.filter((_,l)=>l!==j)));
        if(g<0n){g=-g;v=v.map(x=>-x);counts.negative_original_pivots++}
        must(dot(k,v)===g&&A.every(row=>dot(row,v)===0n),'bad physical cofactor');
        must(g<=fact(r+1)*4n**BigInt(r+1)&&v.every(x=>abs(x)<=fact(r)*4n**BigInt(r)),'height');
        must(A.every(row=>dot(row,u)===0n),'bad starting constraints');
        if(g>maxg)maxg=g;
        for(let x of v)if(abs(x)>maxv)maxv=abs(x);
        const q=BigInt(1+rng(13)),b=q*g,a=nearest(q*dot(k,u),e);
        const err=q*dot(k,u)-a*e,t=b**(s-1n)*err;
        const raw=u.map((x,i)=>b**s*x-b**(s-1n)*a*v[i]*e);
        const child=raw.map((x,i)=>x-t*v[i]);
        must(B.every(row=>dot(row,child)===0n),'projected null space');
        if(err!==0n)counts.nonzero_scalar_residuals++;
        const n=BigInt(1+rng(80)),z=child.map(x=>nearest(n**s*x,e));
        if(B.some(row=>dot(row,z)!==0n))counts.off_subspace_original_nearest_vectors++;
        for(let i=0;i<d;i++){
            const Z=z[i]+n**s*b**(s-1n)*a*v[i];
            const lhs=(b*n)**s*u[i]-Z*e;
            const low=n**s*child[i]-z[i]*e;
            must(lhs===low+n**s*t*v[i],'integer lifting identity');
            must(abs(lhs)<=abs(low)+n**s*abs(t*v[i]),'integer lifting budget');
            counts.exact_ambient_lifts++;
        }
        u=child;A=B;counts.steps++;
    }
    must(u.every(x=>x===0n),'terminal full-rank zero');
    counts.trials++;counts.dimensions[d]++;
}
const result={seed:6108453,range:'d=1..5, degrees 2/3, 28 paths per dimension-degree pair',
    ...counts,max_oriented_pivot:String(maxg),max_cofactor_coordinate:String(maxv),exit:0};
console.log(JSON.stringify(result,null,2));
