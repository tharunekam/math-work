import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

export function overlapTable(rows) {
  function choose(n,j) {
    if (j<0 || j>n) return 0n;
    let v=1n;
    for (let i=0;i<Math.min(j,n-j);i++) v=v*BigInt(n-i)/BigInt(i+1);
    return v;
  }
  function bits(num,den) {
    if (num<=0n||num>den) throw Error("bad probability");
    let d=den.toString(2).length-num.toString(2).length;
    if ((num<<BigInt(d))>den) d--;
    return d;
  }
  const max=Math.max(...rows.map(x=>2*x.k));
  const noIsolated=[];
  for (let j=0;j<=max;j++) {
    let a=1n<<BigInt(j*(j-1)/2);
    for(let i=0;i<j;i++) a-=choose(j,i)*noIsolated[i];
    if (a<0n) throw Error("negative support count");
    noIsolated.push(a);
  }
  function variance(t,N,M) {
    if (BigInt(t)>N||BigInt(t)>M) return null;
    let v=0n,d=1n,f=1n;
    for (let j=1;j<=t;j++) {
      const denom=(N-BigInt(j)+1n)*(M-BigInt(j)+1n);
      d*=denom;
      f*=BigInt(t-j+1);
      v=v*denom+choose(t,j)*f*noIsolated[j];
    }
    return {v,d};
  }
  function matchings(N,M,t) {
    const a=[];
    function rec(S,r,cols) {
      if (S.length===t) {a.push(S.slice());return}
      for(let x=r;x<N;x++) for(let y=0;y<M;y++) if(!cols.has(y)) {
        cols.add(y);S.push(x*M+y);rec(S,x+1,cols);S.pop();cols.delete(y);
      }
    }
    rec([],0,new Set());return a;
  }
  const profileChecks=[];
  for(let N=2;N<=5;N++) for(let M=2;M<=5;M++) for(let t=2;t<=Math.min(N,M,4);t++) {
    const all=matchings(N,M,t);
    const fixed=new Set(all[0]);
    let s=0n;
    for(const S of all) {
      const j=S.filter(i=>fixed.has(i)).length;
      s+=(1n<<BigInt(j*(j-1)/2))-1n;
    }
    const {v,d}=variance(t,BigInt(N),BigInt(M));
    if (s*d!==v*BigInt(all.length)) throw Error("support second-moment mismatch");
    profileChecks.push({N,M,t,matchings:all.length});
  }
  const exhaustive=[];
  for(let N=2;N<=3;N++) for(let M=2;M<=3;M++) for(let t=2;t<=Math.min(N,M);t++) {
    const all=matchings(N,M,t),edges=new Map();
    for(let x=0;x<N*M;x++) for(let y=x+1;y<N*M;y++)
      if(Math.floor(x/M)!==Math.floor(y/M)&&x%M!==y%M) edges.set(x+":"+y,edges.size);
    const masks=all.map(S=>{let m=0;for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)m|=1<<edges.get(S[j]+":"+S[i]);return m});
    const total=2**edges.size;let miss=0n,m1=0n,m2=0n;
    for(let x=0;x<total;x++) {
      const h=BigInt(masks.reduce((acc,m)=>acc+Number((x&m)===m),0));
      if(!h)miss++;m1+=h;m2+=h*h;
    }
    const {v,d}=variance(t,BigInt(N),BigInt(M));
    if (m2*BigInt(total)*d!==m1*m1*(v+d) || miss*(v+d)>BigInt(total)*v)
      throw Error("exhaustive second moment or zero-mass inequality mismatch");
    exhaustive.push({N,M,t,total,miss:miss.toString(),first_sum:m1.toString(),second_sum:m2.toString()});
  }
  const table=rows.map(row=>{
    const t=2*row.k,N=BigInt(row.certified_R_at_least)-1n;
    const q=variance(t,N,N);
    if(!q)return {k:row.k,critical_side_lower:N.toString(),transversal_feasible:false};
    const {v,d}=q, e=bits(v,v+d), ret={k:row.k,critical_side_lower:N.toString(),
      transversal_feasible:true,miss_probability_at_most_two_to_minus:e};
    if(row.k<=10){ret.raw_numerator=v.toString();ret.raw_denominator=(v+d).toString();}
    return ret;
  });
  return {meaning:"Exact support-overlap formula and Paley-Zygmund/Cauchy-Schwarz for uniformly fair fresh square-grid edges. A red 2k-transversal excludes full (2k,2k)-avoidance.",formula:"a_j counts simple labeled graphs on j vertices having no isolated vertex; v=sum_{j>=2} a_j C(t,j) (t)_j / [(N)_j (M)_j]; Pr[zero hits] <= v/(1+v).",verified_small_matching_profiles:profileChecks,exhaustive_colorings:exhaustive,table};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const source = new URL("receipts/alteration-bounds-2-128.json", import.meta.url);
  const inputs = JSON.parse(readFileSync(source, "utf8"));
  process.stdout.write(JSON.stringify(overlapTable(inputs.rows), null, 2) + "\n");
}
