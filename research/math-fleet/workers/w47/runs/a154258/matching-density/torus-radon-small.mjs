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
const audit = q => {
  const cof = makeData(5).cofactors;
  let examined = 0, nondegenerate = 0, positive = 0, negative = 0;
  for(let j=0;j<6;j++) for(let k=0;k<q**(5-j);k++) {
    const n=Array(6).fill(0); n[j]=1;
    let t=k; for(let h=j+1; h<6; h++){ n[h]=t%q; t=Math.floor(t/q); }
    examined++;
    const images=cof.map(m => {const a=Array(q).fill(0); for(const [v,c] of m){const dot=v.reduce((w,x,h) => w+x*n[h],0); a[(dot%q+q)%q]+=c;}return a;});
    if(images.some(a => a.every(c=>c===0)))continue;
    nondegenerate++;
    for(const sign of [5,-5]){const d=Array(q).fill(0); for(let i=0;i<q;i++)for(let h=0;h<q;h++) d[(i+h)%q] += images[0][i]*images[1][h]-sign*images[2][i]*images[3][h];
      if(d.every(z=>z===0)){if(sign===5)positive++;else negative++;}}
  }
  return {q,examined,nondegenerate,positive,negative};
};
console.log(JSON.stringify([2,3,5].map(audit)));
