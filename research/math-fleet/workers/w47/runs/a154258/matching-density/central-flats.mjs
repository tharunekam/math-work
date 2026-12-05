// Exact collision-flat enumeration for the D = U1 U2 - c U3 U4 cofactor identity.
function permutations(xs) {
    if (xs.length===0) return [[]];
    return xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>i!==j)).map(rest=>[x,...rest]));
}
function gcd(a,b) {
    a=Math.abs(a); b=Math.abs(b);
    while(b) [a,b]=[b,a%b];
    return a;
}
function normalized(v) {
    let g=v.reduce(gcd,0);
    if(!g) return v;
    if(v.find(x=>x!==0)<0) g=-g;
    return v.map(x=>x/g);
}
function add(map, key, value) { map.set(key,(map.get(key)||0)+value); }
function array(key) { return key.split(',').map(Number); }
function determinant(omitted) {
    const columns=[[0,0],[1,0],[-1,0],[0,1],[0,-1]].filter((_,i)=>i!==omitted);
    const terms=new Map();
    for(const p of permutations([0,1,2,3])) {
        let sign=omitted%2 ? -1:1;
        for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(p[i]>p[j])sign=-sign;
        add(terms,p.flatMap(j=>columns[j]).join(','),sign);
    }
    return [...terms].map(([k,v])=>[array(k),v]);
}
function makeData(c) {
    const cofactors=[1,2,3,4].map(determinant);
    const D=new Map();
    for(const [i,j,f] of [[0,1,1],[2,3,-c]]) {
        for(const [x,v] of cofactors[i])for(const [y,w] of cofactors[j])
            add(D,x.map((a,h)=>a+y[h]).join(','),f*v*w);
    }
    let central=0;
    const rays=new Map();
    for(const [k,v] of D) {
        if(!v)continue;
        const x=array(k),z=x.slice(2);
        if(x.every(a=>a===0)){central=v;continue;}
        if(x[0]+x[2]+x[4]+x[6] || x[1]+x[3]+x[5]+x[7])throw Error('balance');
        add(rays,normalized(z).join(','),v);
    }
    const entries=[...rays].sort((l,r)=>l[0].localeCompare(r[0]));
    return {rays:entries.map(([k])=>array(k)), weights:entries.map(e=>e[1]),central,
            cofactors:cofactors.map(m=>m.map(([x,v])=>[x.slice(2),v]))};
}
function projector(x,y) {
    let p=0,q=0,d=0;
    for(let i=0;i<x.length&&!d;i++)for(let j=i+1;j<x.length&&!d;j++) {
        d=x[i]*y[j]-x[j]*y[i];if(d){p=i;q=j;}
    }
    if(!d)throw Error('dependent basis');
    const indices=x.map((_,i)=>i).filter(i=>i!==p&&i!==q);
    return z=>{
        let a=z[p]*y[q]-z[q]*y[p], b=x[p]*z[q]-x[q]*z[p];
        return indices.map(k=>d*z[k]-a*x[k]-b*y[k]);
    };
}
function lineQuotient(x,z) {
    const j=x.findIndex(v=>v!==0);
    return z.map((v,k)=>x[j]*v-z[j]*x[k]).filter((_,k)=>k!==j);
}
function actionsOf(rays,weights) {
    const index=new Map(rays.map((x,i)=>[x.join(','),i])),res=[];
    for(const p of permutations([0,1,2,3]))for(const sx of [-1,1])for(const sy of [-1,1]) {
        const perm=rays.map((v,i)=>{
            const w=[-v[0]-v[2]-v[4],-v[1]-v[3]-v[5],...v];
            const z=p.slice(1).flatMap(j=>[w[2*j]*sx,w[2*j+1]*sy]);
            const ix=index.get(normalized(z).join(','));
            if(ix===undefined||weights[ix]!==weights[i])throw Error('invalid symmetry');
            return ix;
        });res.push(perm);
    }return res;
}
function hasNonzeroImage(cofactors,project) {
    return cofactors.every(m=>{
        const image=new Map();
        for(const [x,c] of m)add(image,project(x).join(','),c);
        return [...image.values()].some(v=>v!==0);
    });
}
function groupsOf(vectors,projection) {
    const byKey=new Map();
    vectors.forEach((v,i)=>{
        const key=normalized(projection(v)).join(',');
        if(!byKey.has(key))byKey.set(key,[]);
        byKey.get(key).push(i);
    });return byKey;
}
function audit(c,maxRank) {
    const {rays,weights,central,cofactors}=makeData(c);
    const actions=actionsOf(rays,weights);
    const sign=central<0?1:-1, positive=weights.map((w,i)=>sign*w>0?i:-1).filter(i=>i>=0);
    const lineMaximum=Math.max(...positive.map(i=>sign*weights[i]));
    if(lineMaximum>=Math.abs(central))throw Error('rank one needs separate analysis');
    const entered=new Set(),pairs=[];
    for(const i of positive)for(const j of positive)if(j>i&&!entered.has(i+','+j)) {
        pairs.push([i,j]);
        for(const a of actions)entered.add([a[i],a[j]].sort((x,y)=>x-y).join(','));
    }
    const counts=Array.from({length:5},()=>({tested:0,zero:0,nondegenerate:0}));
    const plus=(x,y)=>x+y;
    for(const [i,j] of pairs) {
        const pr=projector(rays[i],rays[j]),groups=groupsOf(rays,pr);
        const base=groups.get('0,0,0,0');groups.delete('0,0,0,0');
        const total=central+base.map(n=>weights[n]).reduce(plus,0);
        const currentCofactors=cofactors.map(m=>m.map(([x,c])=>[pr(x),c]));
        counts[2].tested++;
        if(total===0) {
            counts[2].zero++;
            if(hasNonzeroImage(currentCofactors,z=>z))counts[2].nondegenerate++;
        }
        const points=[...groups.keys()].map(array);
        const sum=[...groups.values()].map(g=>g.map(z=>weights[z]).reduce(plus,0));
        for(let k=0;k<points.length;k++) {
            const x=points[k];
            counts[3].tested++;
            if(total+sum[k]===0) {
                counts[3].zero++;
                if(hasNonzeroImage(currentCofactors,z=>lineQuotient(x,z)))counts[3].nondegenerate++;
            }
            if(maxRank<4) continue;
            const planes=groupsOf(points,z=>lineQuotient(x,z));
            planes.delete('0,0,0');
            for(const indices of planes.values()) {
                if(indices[0]<k)continue;
                counts[4].tested++;
                if(total+sum[k]+indices.map(t=>sum[t]).reduce(plus,0)!==0)continue;
                counts[4].zero++;
                const second=projector(x,points[indices[0]]);
                if(hasNonzeroImage(currentCofactors,second))counts[4].nondegenerate++;
            }
        }
    }
    return {ratio:c,directions:rays.length,maxRank,positiveRays:positive.length,central,lineMaximum,
            symmetries:actions.length,positivePairRepresentatives:pairs.length,counts};
}

for (const argument of process.argv.slice(2)) console.log(JSON.stringify(audit(Number(argument),4)));
