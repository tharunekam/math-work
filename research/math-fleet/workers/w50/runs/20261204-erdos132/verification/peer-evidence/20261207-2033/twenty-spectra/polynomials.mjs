// Sparse homogeneous mixed Gram terms and their evaluation in the public field models.
export function terms(pattern,solutions,fieldOps) {
  const k=Math.max(...pattern)+1, fields=solutions.map(s=>fieldOps(pattern,s,10,false));
  const mon=[[],[],[],[]],ix=[new Map,new Map,new Map,new Map];
  function list(d,from,v){if(v.length===d){ix[d].set(v.join(","),mon[d].length);mon[d].push(v);return}for(let h=from;h<k;h++)list(d,h,[...v,h])}
  for(let d=0;d<4;d++)list(d,0,[]);
  const at=(d,a)=>ix[d].get(a.sort((u,v)=>u-v).join(","));
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  function q(a,b=1n){if(b===0n)throw Error("zero denominator");const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
  const minus=(a,b)=>q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
  const scale=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
  const divide=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
  function values(d,j){const out=[];for(const f of fields){let a=f.one;for(const h of mon[d][j])a=f.mul(a,f.lengths[h]);const [nums,den]=f.values[a];out.push(...nums.map(x=>q(x,den)))}return out}
  function relations(d){const pivots=[],equations=[],basis=new Map,width=mon[d].length,degree=values(d,0).length;
    for(let j=0;j<width;j++){const col=values(d,j),coeff=Array.from({length:width},()=>q(0n));coeff[j]=q(1n);
      for(let h=0;h<degree;h++){if(!col[h][0]||!basis.has(h))continue;const[u,v]=basis.get(h),r=col[h];for(let t=h;t<degree;t++)col[t]=minus(col[t],scale(r,u[t]));for(let t=0;t<width;t++)if(v[t][0])coeff[t]=minus(coeff[t],scale(r,v[t]))}
      const h=col.findIndex(v=>v[0]!==0n);
      if(h<0){const den=coeff.reduce((l,v)=>lcm(l,v[1]),1n),w=coeff.map(v=>v[0]*(den/v[1])),g=w.reduce(gcd,0n);equations.push(w.map(c=>c/g));}
      else{const pivot=col[h];basis.set(h,[col.map(v=>divide(v,pivot)),coeff.map(v=>divide(v,pivot))]);pivots.push(j);}
    }return {pivots,equations};
  }
  const factors=[];for(let h=0;h<k;h++)factors.push([h,null]);for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)factors.push([i,j]);
  function product(d,row,[i,j]){const out=Array(mon[d+1].length).fill(0n);for(let h=0;h<row.length;h++)if(row[h]){out[at(d+1,[...mon[d][h],i])]+=row[h];if(j!==null)out[at(d+1,[...mon[d][h],j])]-=row[h]}return out}
  function digit(i,j){if(i===j)return -1;if(i>j)[i,j]=[j,i];return pattern[i*(19-i)/2+j-i-1]}
  function cell(o,i,j){return [[digit(o,i),1n],[digit(o,j),1n],[digit(i,j),-1n]].filter(x=>x[0]>=0)}
  const perms=[[0,1,2,1n],[1,2,0,1n],[2,0,1,1n],[0,2,1,-1n],[2,1,0,-1n],[1,0,2,-1n]];
  function minor(o,r,s){const out=Array(mon[3].length).fill(0n);for(const[a,b,c,v]of perms)for(const[i,l]of cell(o,r[0],s[a]))for(const[j,m]of cell(o,r[1],s[b]))for(const[h,t]of cell(o,r[2],s[c]))out[at(3,[i,j,h])]+=v*l*m*t;return out}
  const packed=(d,row)=>row.flatMap((c,j)=>c===0n?[]:[[mon[d][j],c.toString()]]);
  return {k,mon,gcd,product,factors,minor,relations,packed,degree:fields.map(f=>f.values[f.one][0].length)};
}
