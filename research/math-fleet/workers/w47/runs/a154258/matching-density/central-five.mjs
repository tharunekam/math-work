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
    const survivors=[];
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
                if(hasNonzeroImage(currentCofactors,second)) {
                      counts[4].nondegenerate++;
                      const k1=groups.get(points[k].join(','))[0], k2=groups.get(points[indices[0]].join(','))[0];
                      survivors.push([rays[i],rays[j],rays[k1],rays[k2]]);
                  }
            }
        }
    }
    return {survivors,ratio:c,directions:rays.length,maxRank,positiveRays:positive.length,central,lineMaximum,
            symmetries:actions.length,positivePairRepresentatives:pairs.length,counts};
}

function isPrime(n) {
  if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;
}
function pow(a,b,m) {
  let p=1;while(b){if(b%2===1)p=p*a%m;a=a*a%m;b=Math.floor(b/2);}return p;
}
function inField(a,q) { return ((a%q)+q)%q; }
function kernelModQ(rows,q) {
  const a=rows.map(x=>x.map(z=>inField(z,q))),piv=[];
  let rank=0;
  for(let j=0;j<6 && rank<4;j++){
    const n=a.findIndex((v,k)=>k>=rank&&v[j]!==0);
    if(n<0)continue;
    [a[n],a[rank]]=[a[rank],a[n]];
    const inverse=pow(a[rank][j],q-2,q);
    a[rank]=a[rank].map(x=>x*inverse%q);
    for(let i=0;i<a.length;i++)if(i!==rank){
      const f=a[i][j];a[i]=a[i].map((v,l)=>inField(v-f*a[rank][l],q));
    }
    piv.push(j);rank++;
  }
  const out=[];
  for(let j=0;j<6;j++)if(!piv.includes(j)){
    const x=Array(6).fill(0);x[j]=1;
    for(let i=0;i<rank;i++)x[piv[i]]=inField(-a[i][j],q);
    out.push(x);
  }
  return out;
}
function slopeAudit(records,start,end) {
  const co=makeData(5).cofactors,statistics=[];
  for(let q=start;q<=end;q++){
    if(!isPrime(q))continue;
    let L=2*q+1;while(!isPrime(L))L+=q;
    let root=1;for(let a=2;root===1;a++)root=pow(a,(L-1)/q,L);
    const powers=[1];for(let i=1;i<q;i++)powers.push(powers.at(-1)*root%L);
    if(powers.at(-1)*root%L!==1 || L*L*6>=Number.MAX_SAFE_INTEGER)throw Error('field bounds');
    let tested=0,screen=0,degenerate=0,relations=[];
    for(let j=0;j<records.length;j++){
      const basis=kernelModQ(records[j],q);
      if(basis.length!==2)throw Error('singular rational flat at '+q);
      const monomials=co.map(m=>m.map(([x,v])=>{
        const proj=basis.map(b=>inField(b.reduce((s,b,i)=>s+b*x[i],0),q));
        return [proj[0],proj[1],v];
      }));
      for(let t=-1;t<q;t++) {
        tested++;
        const weight=m=>m.reduce((s,[a,b,v])=>s+v*powers[t===-1?b:(a+t*b)%q],0);
        const z=monomials.map(weight).map(k=>inField(k,L));
        if((z[0]*z[1]-5*z[2]*z[3])%L!==0)continue;
        screen++;
        const exact=monomials.map(m=>{
          const out=new Map();for(const [a,b,v] of m)add(out,t===-1?b:(a+t*b)%q,v);
          return [...out].filter(pair=>pair[1]!==0);
        });
        if(exact.some(m=>m.length===0)){degenerate++;continue;}
        const v=new Map();
        for(const [g,h,c] of [[0,1,1],[2,3,-5]])
          for(const [a,d] of exact[g])for(const [b,e] of exact[h])add(v,(a+b)%q,c*d*e);
        if([...v.values()].every(n=>n===0))relations.push([j,t]);
      }
    }
    statistics.push({q,auxiliaryPrime:L,projectiveSlopesWithMultiplicity:tested,auxiliaryZeros:screen,degenerate,nondegenerateExactRelations:relations});
  }
  return statistics;
}

function detSquare(rows) {
    const a=rows.map(r=>r.slice()),n=a.length;
    if(n===1)return a[0][0];
    let sign=1,previous=1;
    for(let k=0;k<n-1;k++){
        const j=a.findIndex((r,i)=>i>=k&&r[k]!==0);if(j<0)return 0;
        if(j!==k){[a[j],a[k]]=[a[k],a[j]];sign=-sign;}
        for(let u=k+1;u<n;u++){
            for(let v=k+1;v<n;v++){
                const num=a[u][v]*a[k][k]-a[u][k]*a[k][v];
                if(!Number.isSafeInteger(num)||num%previous!==0)throw Error('determinant overflow/inexact');
                a[u][v]=num/previous;
            }
        }
        previous=a[k][k];
    }
    return sign*a[n-1][n-1];
}
function normalOf(rows) {
    return normalized(Array.from({length:6},(_,j)=>(j%2===0?1:-1)*detSquare(rows.map(r=>r.filter((_,k)=>j!==k)))));
}
function auditFive(start,end) {
    const {rays,weights,central,cofactors}=makeData(5),actions=actionsOf(rays,weights);
    const positive=weights.map((v,i)=>v>0?i:-1).filter(i=>i!==-1);
    const entered=new Set(),pairs=[];
    for(const i of positive)for(const j of positive)if(j>i&&!entered.has(i+','+j)){
        pairs.push([i,j]);for(const a of actions)entered.add([a[i],a[j]].sort((x,y)=>x-y).join(','));
    }
    const classified=new Map();let tested=0,zeros=0;
    const plus=(a,b)=>a+b;
    for(let pair=start;pair<Math.min(end,pairs.length);pair++) {
        const [i,j]=pairs[pair],pr=projector(rays[i],rays[j]),g4=groupsOf(rays,pr);
        const fixed=g4.get('0,0,0,0');g4.delete('0,0,0,0');
        const base=central+fixed.map(n=>weights[n]).reduce(plus,0);
        const points4=[...g4.keys()].map(array),groups4=[...g4.values()];
        const W4=groups4.map(g=>g.map(z=>weights[z]).reduce(plus,0));
        for(let k=0;k<points4.length;k++){
            const z=points4[k],g3=groupsOf(points4,v=>lineQuotient(z,v));
            g3.delete('0,0,0');
            const points3=[...g3.keys()].map(array),groups3=[...g3.values()];
            const W3=groups3.map(g=>g.map(z=>W4[z]).reduce(plus,0));
            const m4=groups3.map(g=>g[0]);
            for(let l=0;l<points3.length;l++){
                if(m4[l]<k)continue;
                const y=points3[l];let j0=y.findIndex(v=>v!==0);
                const idx=[0,1,2].filter(t=>t!==j0),a0=y[j0],a1=y[idx[0]],a2=y[idx[1]];
                const planes=new Map();
                for(let m=0;m<points3.length;m++)if(m!==l){
                    const t=points3[m],p=a0*t[idx[0]]-a1*t[j0],q=a0*t[idx[1]]-a2*t[j0];
                    let g=gcd(p,q);if(p<0||(p===0&&q<0))g=-g;
                    const key=(p/g)+','+(q/g);
                    let o=planes.get(key);
                    if(o){o.sum+=W3[m];if(m<l||m4[m]<k)o.valid=false;}
                    else planes.set(key,{first:m,sum:W3[m],valid:m>=l&&m4[m]>=k});
                }
                for(const v of planes.values()){
                    if(!v.valid)continue;tested++;
                    if(base+W4[k]+W3[l]+v.sum!==0)continue;zeros++;
                    const r0=groups4[k][0],r1=groups4[m4[l]][0],r2=groups4[m4[v.first]][0];
                    const n=normalOf([rays[i],rays[j],rays[r0],rays[r1],rays[r2]]);
                    const name=n.join(',');
                    if(classified.has(name))continue;
                    const project=x=>x.reduce((s,v,t)=>s+v*n[t],0);
                    const alive=hasNonzeroImage(cofactors,x=>[project(x)]);
                    classified.set(name,alive);
                }
            }
        }
    }
    return {start,end,totalRepresentatives:pairs.length,tested,zeros,
            neutralNormals:classified.size,nondegenerateNormals:[...classified].filter(e=>e[1]).map(e=>e[0])};
}
function normalAudit(normals,start,end) {
    const co=makeData(5).cofactors,primes=[];
    for(let q=start;q<=end;q++)if(isPrime(q))primes.push(q);
    const result=primes.map(q=>({q,tested:0,degenerate:0,nondegenerateRelations:[]}));
    for(const name of normals) {
        const n=array(name);
        const m=co.map(terms=>terms.map(([x,c])=>[x.reduce((s,t,i)=>s+t*n[i],0),c]));
        const D=new Map();
        for(const [i,j,f] of [[0,1,1],[2,3,-5]])for(const [a,c] of m[i])for(const [b,e] of m[j])
            add(D,a+b,f*c*e);
        const nz=[...D].filter(p=>p[1]!==0);if(nz.length===0)throw Error('nonzero rational norm');
        for(const r of result) {
            const q=r.q;r.tested++;
            const E=new Map();for(const [v,c] of nz)add(E,inField(v,q),c);
            if([...E.values()].some(c=>c!==0))continue;
            let degenerate=m.some(terms=>{
                const c=new Map();for(const [v,k] of terms)add(c,inField(v,q),k);
                return [...c.values()].every(n=>n===0);
            });
            if(degenerate)r.degenerate++;else r.nondegenerateRelations.push(n);
        }
    }
    return result;
}
const four=audit(5,4),five=auditFive(0,325);
console.log(JSON.stringify({rankFour:slopeAudit(four.survivors,101,460),rationalFive:five,rankFive:normalAudit(five.nondegenerateNormals,67,460)}));
