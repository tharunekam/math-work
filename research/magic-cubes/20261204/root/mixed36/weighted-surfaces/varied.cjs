function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function variedSeeds(H,skip,take){
 const cap=3*H**3,scales=new Uint16Array(cap+1).fill(1);
 for(let t=2;t**3<=cap;t++){const k=t**3;for(let s=k;s<=cap;s+=k)scales[s]=t;}
 const pos=new Map(),exclude=new Set(skip),cube=Array.from({length:H+1},(_,j)=>j**3);
 function add(M,K,row){const g=row.map(Math.abs).reduce(gcdNumber),x=row.map(n=>n/g);if(!M.has(K))M.set(K,new Map());M.get(K).set(x.join(","),x);}
 for(let a=1;a<=H;a++)for(let b=a+1;b<=H;b++)for(let c=b+1;c<=H;c++){
  if(gcdNumber(gcdNumber(a,b),c)!==1)continue;const S=cube[a]+cube[b]+cube[c],d=scales[S],K=S/(d**3);
  if(!exclude.has(K))add(pos,K,[a,b,c,d]);
 }const ranked=[...pos].filter(x=>x[1].size>=2).sort((a,b)=>b[1].size-a[1].size||a[0]-b[0]),valid=new Set(ranked.slice(0,take).map(r=>r[0]));const neg=new Map();
 for(let a=-H;a<0;a++)for(let b=a;b<=H;b++)for(let c=Math.max(1,b);c<=H;c++){const S=a**3+b**3+c**3;if(S<=0)continue;const d=scales[S],K=S/(d**3);if(valid.has(K))add(neg,K,[a,b,c,d]);}
 return {H,eligible:ranked.length,groups:ranked.slice(0,take).map(([k,row])=>[k,[...row.values()],[...(neg.get(k)?.values()||[])]])};
}function weightedSearch(K,initial,limit=36,box=45,R=4,signedInput=null){
 const PERMS=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],FILTERS=[73,97,43,61,67,79,103,109,127,139,151,157,163,181].filter(p=>K%p!==0).slice(0,9); 
 const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 const all=new Map(),seeds=[],used=new Set(), k=BigInt(K);
 function record(v){if(!v[3])return false;if(v[3]<0n)v=v.map(x=>-x);if(v.slice(0,3).some(t=>t<=0n))return false;const z=v.reduce(g);const t=v.map(x=>x/z),abc=t.slice(0,3).sort((a,b)=>a<b?-1:a>b?1:0);if(abc[0]===abc[1]||abc[1]===abc[2])return false;
  if(abc.reduce((s,x)=>s+x**3n,0n)!==k*t[3]**3n)throw Error("bad rational row");const row=abc.concat(t[3]).map(x=>x<2n**50n?Number(x):String(x)),key=row.join(",");if(all.has(key))return false;all.set(key,row);return true;
 }
 function addSeed(v){if(v[3]<=0n||v.reduce(g)!==1n)return;const h=v.join(",");if(used.has(h))return;used.add(h);seeds.push(v);}
 for(const row of initial)record(row.map(BigInt));
 for(const row of initial.slice(0,limit))addSeed(row.map(BigInt));
 const signed=signedInput?signedInput.map(v=>v.map(BigInt)):[];const inv=new Map();for(let b=-box;b<=box;b++)inv.set(b**3,b);
 if(!signedInput) for(let d=1;d<=box;d++)for(let a=-box;a<0;a++)for(let b=a;b<=box;b++){const c=inv.get(K*d**3-a**3-b**3);if(c===undefined||c<b)continue;const v=[a,b,c,d].map(BigInt);if(v.reduce(g)===1n)signed.push(v);}
 for(const v of signed.slice(0,limit))addSeed(v);
 const tri=(p,q,r)=>p[0]*q[0]*r[0]+p[1]*q[1]*r[1]+p[2]*q[2]*r[2]-k*p[3]*q[3]*r[3];
 const out={K,archived_rows:all.size,chosen_seeds:seeds.length,signed_seeds_available:signed.length,chord_lines:0,new_chord_rows:0,tangent_lines:0,new_tangent_rows:0};
 for(let i=0;i<seeds.length;i++)for(let j=0;j<=i;j++)for(const order of PERMS){
  const p=seeds[i],q=order.map(h=>seeds[j][h]).concat(seeds[j][3]);out.chord_lines++;
  const a=tri(p,p,q),b=tri(p,q,q);if(!a||!b)continue;
  if(record(p.map((x,h)=>b*x-a*q[h])))out.new_chord_rows++;
 }
 for(const p of seeds)for(let t=0;t<3;t++)if(p[t]){const [i,j]=[0,1,2].filter(x=>x!==t);
  for(let m=-R;m<=R;m++)for(let n=0;n<=R;n++){if((!m&&!n)||g(BigInt(m),BigInt(n))!==1n)continue;
   const v=[0n,0n,0n,0n],A=p[t]**2n;v[i]=BigInt(m)*A;v[j]=BigInt(n)*A;v[t]=-BigInt(m)*p[i]**2n-BigInt(n)*p[j]**2n;
   if(tri(p,p,v)!==0n)throw Error("tangent");const a=tri(p,v,v),b=tri(v,v,v);out.tangent_lines++;if(!a||!b)continue;
   if(record(p.map((x,h)=>b*x-3n*a*v[h])))out.new_tangent_rows++;
  }
 }const rows=[...all.values()];out.rows=rows.length;out.denominator_above_2500=rows.filter(v=>BigInt(v[3])>2500n).length;
 const fields=FILTERS.map(field);let ctrl=0;
 for(const row of rows)for(const k0 of [3,4]){for(const f of fields){const c=signature(row,f);if(!f.ok[c*f.n+f.permute[c][k0]])throw Error("local filter lost Latin control");}
  const e=exact(row,row,PERMS[k0]);if(!e.positive||e.number!==3||!e.shared)throw Error("failed exact Latin control");ctrl++;}
 const n=Math.min(25,rows.length),mini=rows.slice(0,n),small=prepare(mini)(0,n);let wins=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(const perm of PERMS)if(exact(mini[i],mini[j],perm).witness)wins++;
 if(wins!==small.witnesses.length)throw Error("small direct witness count");
 const search=prepare(rows),hit=search(0,rows.length);return {construction:out,cyclic_controls:ctrl,small_direct_orientations:3*n*(n-1),search:hit};
function icbrt(n) {
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){
    const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y;
  }
}
function field(p) {
  const cubes=new Uint8Array(p),inv=new Uint16Array(p);
  for(let x=0;x<p;x++){cubes[x**3%p]=1;if(x)for(let z=1;z<p;z++)if(x*z%p===1){inv[x]=z;break;}}
  const tab=new Uint16Array(p*p),triples=[[0,0,0]];
  for(let x=0;x<p;x++)if(cubes[x])for(let y=0;y<p;y++)if(cubes[y]){
    const z=(2*p+K%p-x-y)%p;if(!cubes[z])continue;tab[x*p+y]=triples.length;triples.push([x,y,z]);
  }
  const n=triples.length,ok=new Uint8Array(n*n),adj=[];
  for(let i=0;i<n;i++){const al=[];for(let j=0;j<n;j++){
    if(!i||!j||triples[i].every((x,k)=>cubes[(2*p+K%p-x-triples[j][k])%p])){
      ok[i*n+j]=1;al.push(j);
    }
  }adj.push(al);}
  const permute=Array.from({length:n},(_,i)=>Uint16Array.from(PERMS.map(pi=>i?tab[triples[i][pi[0]]*p+triples[i][pi[1]]]:0)));
  return {p,n,inv,tab,ok,adj,permute};
}
function signature(row,f){
  const p=f.p, rem=x=>typeof x==='number'?x%p:Number(BigInt(x)%BigInt(p)),d=rem(row[3]);
  if(!d)return 0;
  const inv=f.inv[d], a=((rem(row[0])*inv)%p)**3%p, b=((rem(row[1])*inv)%p)**3%p;
  const result=f.tab[a*p+b];if(!result)throw Error('missing residue');return result;
}
function exact(a,b,pi){
  const d=BigInt(a[3]),e=BigInt(b[3]), h=d*e, A=a.slice(0,3).map(x=>BigInt(x)*e),
    B=pi.map(i=>BigInt(b[i])*d), residual=A.map((v,i)=>BigInt(K)*h**3n-v**3n-B[i]**3n);
  if(residual.some(x=>x<=0n))return {positive:false,shared:new Set([...A,...B]).size!==6};
  const C=residual.map(icbrt),number=C.filter((v,i)=>v**3n===residual[i]).length;
  const shared=new Set([...A,...B]).size!==6;
  const witness=(number===3&&new Set([...A,...B,...C]).size===9)
    ?{denominator:String(h),rows:[A,B,C].map(row=>row.map(String))}:null;
  return {positive:true,shared,number,witness};
}
function prepare(rows,filters=FILTERS) {
  const N=rows.length, fields=filters.map(field), cls=fields.map(f=>Uint16Array.from(rows,r=>signature(r,f)));
  const f=fields[0],g=fields[1],size=f.n*g.n,offset=new Uint32Array(size+1);
  function bucket(i,k){return f.permute[cls[0][i]][k]*g.n+g.permute[cls[1][i]][k];}
  for(let i=0;i<N;i++)for(let k=0;k<6;k++)offset[bucket(i,k)+1]++;
  for(let i=1;i<=size;i++)offset[i]+=offset[i-1];
  const curr=offset.slice(),seats=new Uint32Array(6*N);
  for(let i=0;i<N;i++)for(let k=0;k<6;k++)seats[curr[bucket(i,k)]++]=i*6+k;
  const oriented=fields.slice(2,7).map((f,j)=>{
    const out=new Uint16Array(6*N);for(let v=0;v<seats.length;v++){const s=seats[v];
    out[v]=f.permute[cls[j+2][Math.floor(s/6)]][s%6];}return out;
  });
  const ok=fields.map(x=>x.ok),xf=new Int32Array(fields.length);
  return function search(lo,hi) {
  const info={lo,hi,rows:N,orientations:0,two_prime_pass:0,seven_prime_pass:0,all_prime_pass:0,
      positive_exact:0,shared_after_seven:0,positive_cube_counts:[0,0,0,0],witnesses:[]};
  for(let i=lo;i<hi;i++){
    const threshold=(i+1)*6;info.orientations+=(N-i-1)*6;
    for(let j=2;j<fields.length;j++)xf[j]=cls[j][i]*fields[j].n;
    for(const a of f.adj[cls[0][i]])for(const b of g.adj[cls[1][i]]){
      const key=a*g.n+b,end=offset[key+1];let left=offset[key],right=end;
      if(left===end||seats[end-1]<threshold)continue;
      while(left<right){const mid=(left+right)>>>1;if(seats[mid]<threshold)left=mid+1;else right=mid;}
      info.two_prime_pass+=end-left;
      for(let v=left;v<end;v++){
        if(!ok[2][xf[2]+oriented[0][v]] || !ok[3][xf[3]+oriented[1][v]] ||
           !ok[4][xf[4]+oriented[2][v]] || !ok[5][xf[5]+oriented[3][v]] ||
           !ok[6][xf[6]+oriented[4][v]])continue;
        info.seven_prime_pass++;const s=seats[v],j=Math.floor(s/6),k=s%6;
        let passed=true;for(let t=7;t<fields.length;t++){
          if(!ok[t][xf[t]+fields[t].permute[cls[t][j]][k]]){passed=false;break;}}
        if(passed)info.all_prime_pass++;
        const x=exact(rows[i],rows[j],PERMS[k]);if(x.shared)info.shared_after_seven++;
        if(x.positive){info.positive_exact++;info.positive_cube_counts[x.number]++;}
        if(x.witness)info.witnesses.push({i,j,permutation:PERMS[k],...x.witness});
      }
    }
  }
  return info;
  };
}


}
const grouped=variedSeeds(65,[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,21,26,28,30,36,43,50,91,1729],160);
console.log(JSON.stringify(grouped.groups.map(([k,a,b])=>weightedSearch(k,a,30,0,4,b)),null,2));
