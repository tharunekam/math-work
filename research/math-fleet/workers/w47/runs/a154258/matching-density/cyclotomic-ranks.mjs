// Exact finite test of four independent cyclotomic evaluation rows.
// q must be an odd prime. Arithmetic uses a split auxiliary prime above 10000.
function isPrime(n) {
    if (n < 2) return false;
    for (let i=2;i*i<=n;i++) if (n%i===0) return false;
    return true;
}
function power(a,n,p) {
    let value=1;
    while (n) {
        if (n%2) value=value*a%p;
        a=a*a%p;
        n=Math.floor(n/2);
    }
    return value;
}
function det3(a,b,c,i,j,k) {
    return a[i]*(b[j]*c[k]-b[k]*c[j])
         - a[j]*(b[i]*c[k]-b[k]*c[i])
         + a[k]*(b[i]*c[j]-b[j]*c[i]);
}
function audit(q) {
    if (!isPrime(q) || q<7 || q>101) throw Error('expected a prime in [7,101]');
    let p=1+q*Math.ceil(10000/q);
    while(!isPrime(p)) p+=q;
    if(6*p*p*p>=Number.MAX_SAFE_INTEGER) throw Error('determinant range');
    let root=1;
    for(let a=2;root===1;a++) root=power(a,(p-1)/q,p);
    const mod=x=>((x%p)+p)%p;
    const n=q*q, signs=[-5,5], maximum=[0,0], examples=[null,null];
    let choices=0, rankAtMostThree=0, nondegenerateRelations=[0,0];
    const rr=[];
    for(let g=1;g<q;g++) {
        let rootg=power(root,g,p), z=[1];
        for(let i=1;i<q;i++) z[i]=z[i-1]*rootg%p;
        const rows=[];
        for(let i=0;i<q;i++) for(let j=0;j<q;j++)
            rows.push([z[i]-1,z[(q-i)%q]-1,z[j]-1,z[(q-j)%q]-1]);
        rr.push(rows);
    }
    for(let slope=0;slope<q;slope++) {
        const bidx=q+slope;
        for(let ci=1;ci<n;ci++) {
            if(ci===bidx) continue;
            for(let di=ci+1;di<n;di++) {
                if(di===bidx) continue;
                choices++;
                let possible=[true,true], used=[false,false,false,false];
                let hits=null;
                for(const rows of rr) {
                    const b=rows[bidx], c=rows[ci], d=rows[di];
                    const u=[mod(det3(b,c,d,1,2,3)) ,mod(-det3(b,c,d,0,2,3)),
                             mod(det3(b,c,d,0,1,3)),mod(-det3(b,c,d,0,1,2))];
                    if(u.every(v=>v===0)) continue;
                    for(let k=0;k<4;k++) if(u[k])used[k]=true;
                    for(let k=0;k<2;k++) if((u[0]*u[1]-signs[k]*u[2]*u[3])%p!==0)
                        possible[k]=false;
                    if(!possible[0]&&!possible[1])break;
                    const zero=i=>(rows[i][0]*u[0]+rows[i][1]*u[1]+rows[i][2]*u[2]+rows[i][3]*u[3])%p===0;
                    if(hits===null) {
                        hits=[];
                        for(let i=0;i<n;i++) if(zero(i))hits.push(i);
                    } else hits=hits.filter(zero);
                }
                if(!possible[0]&&!possible[1])continue;
                if(!used.some(Boolean)){rankAtMostThree++;continue;}
                if(!used.every(Boolean))continue;
                for(let k=0;k<2;k++) if(possible[k]){
                    nondegenerateRelations[k]++;
                    if(hits.length>maximum[k]){
                        maximum[k]=hits.length;
                        examples[k]=hits.map(i=>[Math.floor(i/q),i%q]);
                    }
                }
            }
        }
    }
    return {q,auxiliaryPrime:p,primitiveRootOfOrderQ:root,normalizedChoices:choices,
            rankAtMostThree,signs,nondegenerateRelations,maximumRankFourHits:maximum,examples};
}
for (const arg of process.argv.slice(2)) console.log(JSON.stringify(audit(Number(arg))));
