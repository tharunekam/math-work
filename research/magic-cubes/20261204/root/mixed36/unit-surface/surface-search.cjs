'use strict';

const PERMS = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const FILTERS = [97,127,139,151,109,157,103,163,181,193,199,211];
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function lex(a,b) { for(let k=0;k<a.length;k++) { if(a[k]<b[k])return -1; if(a[k]>b[k])return 1; } return 0; }
function seeds(bound) {
  const buckets = new Map(), points = new Map();
  for(let a=1;a<=bound;a++) for(let b=a;b<=bound;b++) {
    const k=a**3+b**3; if(!buckets.has(k)) buckets.set(k,[]); buckets.get(k).push([a,b]);
  }
  function add(vals) {
    if(vals.map(Math.abs).reduce(gcd)!==1) return;
    const p=vals.sort((a,b)=>a-b), n=p.map(x=>-x).reverse();
    const rep=p.join(',')<n.join(',')?p:n; points.set(rep.join(','),rep);
  }
  for(let d=2;d<=bound;d++) for(let c=1;c<d;c++)
    for(const [a,b] of buckets.get(d**3-c**3)||[]) if(b<=c) add([a,b,c,-d]);
  for(const list of buckets.values()) for(let i=0;i<list.length;i++) for(let j=0;j<i;j++)
    add([list[i][0],list[i][1],-list[j][0],-list[j][1]]);
  return [...points.values()].sort(lex);
}
function perms4(v) {
  const a=[]; for(let k=0;k<4;k++) for(const p of PERMS) {
    const rest=v.filter((_,i)=>i!==k); a.push([v[k],...p.map(i=>rest[i])]);
  } return a;
}
function normalize(raw) {
  const num=typeof raw[0]==='number',abs=x=>x<0?-x:x;
  let pos=0;
  for(const x of raw) { if(!x) return null; if(x>0)pos++; }
  if(pos!==1 && pos!==3)return null;
  const divisor=raw.map(abs).reduce(gcd), result=[];
  let d;
  for(const x of raw) { const mag=abs(x)/divisor;
    if((x>0)===(pos===1))d=mag; else result.push(mag);
  }
  result.sort((a,b)=>a<b?-1:a>b?1:0);
  if(result[0]===result[1] || result[1]===result[2])return null;
  result.push(d);
  return num?result:(d<=2n**51n?result.map(Number):result.map(String));
}
function generate(chordBound=200,tangentBound=100,slope=11) {
  const points=seeds(chordBound),tangents=seeds(tangentBound);
  const rows=[],keys=new Set(),info={chord_seeds:points.length,tangent_seeds:tangents.length,
    chord_lines:0,chord_both_zero:0,chord_one_zero:0,chord_positive:0,chord_unique:0,
    tangent_lines:0,tangent_positive:0,tangent_unique:0,tangent_overlap:0,tangent_above_2_pow_51:0};
  const ps=points.map(perms4);
  function emit(row) {const k=row.join(',');if(keys.has(k))return false; keys.add(k);rows.push(row);return true;}
  for(let i=0;i<points.length;i++)for(let j=0;j<=i;j++)for(const q of ps[j]){
    const p=points[i];let a=0,b=0;
    for(let k=0;k<4;k++){a+=p[k]*p[k]*q[k];b+=p[k]*q[k]*q[k];}
    info.chord_lines++;
    if(!a&&!b){info.chord_both_zero++;continue;}
    if(!a||!b){info.chord_one_zero++;continue;}
    const r=normalize(p.map((v,k)=>b*v-a*q[k]));
    if(r){info.chord_positive++;if(emit(r))info.chord_unique++;}
  }
  const slopes=[[1,0]];
  for(let n=1;n<=slope;n++)for(let m=-slope;m<=slope;m++) if(gcd(Math.abs(m),n)===1)slopes.push([m,n]);
  const tkeys=new Set();
  for(const point of tangents){
    const p=point.map(BigInt);
    for(let o=0;o<4;o++)for(let t=0;t<4;t++)if(o!==t){
      const [i,j]=[0,1,2,3].filter(k=>k!==o&&k!==t),t2=p[t]**2n, i2=p[i]**2n, j2=p[j]**2n;
      const g1=gcd(t2,i2),g2=gcd(t2,j2);
      for(const [m0,n0] of slopes){
        const m=BigInt(m0),n=BigInt(n0),v=[0n,0n,0n,0n];
        v[i]=m*(t2/g1);v[j]=n*(t2/g2);v[t]=-m*(i2/g1)-n*(j2/g2);
        let a=0n,b=0n;for(let k=0;k<4;k++){a+=p[k]*v[k]**2n;b+=v[k]**3n;}
        info.tangent_lines++;
        if(!a||!b) continue;
        const r=normalize(p.map((x,k)=>b*x-3n*a*v[k]));
        if(r){info.tangent_positive++;const key=r.join(',');
          if(!tkeys.has(key)){tkeys.add(key);info.tangent_unique++;
            if(typeof r[0]==='string')info.tangent_above_2_pow_51++;
            if(!emit(r))info.tangent_overlap++;}
        }
      }
    }
  }
  return {rows,info};
}
function icbrt(n) {
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){
    const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y;
  }
}
function catalog(rows) {
  let tall=0,large=0,max=rows[0],control=0;
  for(const row of rows){
    const [a,b,c,d]=row.map(BigInt);
    if(!(0n<a&&a<b&&b<c&&c<d&&gcd(gcd(a,b),gcd(c,d))===1n&&a**3n+b**3n+c**3n===d**3n))throw Error('bad row '+row);
    if(d>2500n)tall++; if(d>2n**51n)large++;
    if(d>BigInt(max[3]))max=row;
    const w=[a*d,b*d,c*d], mass=d**6n;
    for(let shift=1;shift<=2;shift++){
      for(let i=0;i<3;i++){const v=mass-w[i]**3n-w[(i+shift)%3]**3n;
        if(icbrt(v)!==w[(i+3-shift)%3]) throw Error('failed cyclic control');}
      control++;
    }
  }
  return {rows:rows.length,height_above_2500:tall,height_above_2_pow_51:large,
    cyclic_controls:control,maximum_height_row:max};
}
function field(p) {
  const cubes=new Uint8Array(p),inv=new Uint16Array(p);
  for(let x=0;x<p;x++){cubes[x**3%p]=1;if(x)for(let z=1;z<p;z++)if(x*z%p===1){inv[x]=z;break;}}
  const tab=new Uint16Array(p*p),triples=[[0,0,0]];
  for(let x=0;x<p;x++)if(cubes[x])for(let y=0;y<p;y++)if(cubes[y]){
    const z=(2*p+1-x-y)%p;if(!cubes[z])continue;tab[x*p+y]=triples.length;triples.push([x,y,z]);
  }
  const n=triples.length,ok=new Uint8Array(n*n),adj=[];
  for(let i=0;i<n;i++){const al=[];for(let j=0;j<n;j++){
    if(!i||!j||triples[i].every((x,k)=>cubes[(2*p+1-x-triples[j][k])%p])){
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
    B=pi.map(i=>BigInt(b[i])*d), residual=A.map((v,i)=>h**3n-v**3n-B[i]**3n);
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

function addReceipts(parts) {
  const total={orientations:0,two_prime_pass:0,seven_prime_pass:0,all_prime_pass:0,positive_exact:0,
    shared_after_seven:0,positive_cube_counts:[0,0,0,0],witnesses:[]};
  for(const p of parts){for(const k of Object.keys(total)) {
    if(k==='positive_cube_counts')for(let i=0;i<4;i++)total[k][i]+=p[k][i];
    else if(k==='witnesses')total[k].push(...p[k]); else total[k]+=p[k];
  }}return total;
}
const crypto=require('node:crypto');
const args=process.argv.slice(2), cmd=args[0]||'--stats';
const {rows,info}=generate();
if(cmd==='--catalog') {
  for(const row of rows)process.stdout.write(row.join('\t')+'\n');
} else if(cmd==='--stats') {
  console.log(JSON.stringify({info,report:catalog(rows)},null,2));
} else if(cmd==='--digest') {
  const hash=crypto.createHash('sha256');for(const row of rows) hash.update(row.join('\t')+'\n');
  console.log(hash.digest('hex'));
} else if(cmd==='--search') {
  const lo=Number(args[1]||0), hi=Number(args[2]||rows.length), step=Number(args[3]||8192);
  if(!Number.isInteger(lo)||lo<0||!Number.isInteger(hi)||hi<lo||hi>rows.length||
      !Number.isInteger(step)||step<=0) throw Error('invalid range');
  const run=prepare(rows),chunks=[];
  for(let i=lo;i<hi;i+=step){const out=run(i,Math.min(i+step,hi));chunks.push(out);console.log(JSON.stringify(out));}
  console.log(JSON.stringify({total:addReceipts(chunks)}));
} else throw Error('use --catalog, --stats, --digest, or --search [lo hi step]');
