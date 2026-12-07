"use strict";
const {createHash}=require("node:crypto");
const {optimize,enumerateCores}=require("./check-split-classes.cjs");
const sha256=s=>createHash("sha256").update(s,"utf8").digest("hex");

function scanAllPairs(qList,G=35929,D=721) {
  const B=BigInt(G);
  function iroot(n,k) {
    if(n<2n)return n;const K=BigInt(k);
    let x=1n<<BigInt(Math.ceil(n.toString(2).length/k));
    for(;;){let y=((K-1n)*x+n/(x**(K-1n)))/K;if(y>=x)return x;x=y}
  }
  function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
  function factorPlus(n,mult,map){
    for(let p=2;p*p<=n;p+=(p===2?1:2))while(n%p===0){n/=p;map.set(p,(map.get(p)||0)+mult)}
    if(n>1)map.set(n,(map.get(n)||0)+mult);
  }
  const primes=[5,11,17,23,29,41,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151];
  const tabs=primes.map(p=>{
    const fine=new Uint8Array(p*p),cube=new Uint8Array(p);
    for(let t=0;t<p;t++)cube[t]=t**3%p;
    for(let r=0;r<p;r++)for(let h=0;h<p;h++){
      const want=G*cube[r]%p;
      for(let x=0;x<p;x++)if((cube[(x+h)%p]-cube[x]+p)%p===want){fine[r*p+h]=1;break}
    }
    return fine;
  });
  const st={q:0,divisors:0,modular_survivors:0,positive_pairs:0,primitive_pairs:0,cube_columns:0,new_columns:0,normalized_pairs:{},normalized_columns:{}};
  for(const q of qList){
    st.q++;const Q=BigInt(q),Q3=Q**3n,outer=B*Q3,inner=BigInt(D)*Q3;
    const hmax=Number(iroot(outer-1n,3));
    const fs=new Map();factorPlus(q,3,fs);factorPlus(G,1,fs);
    const primesAndExps=[...fs.entries()].sort((a,b)=>b[0]-a[0]);
    const rows=primes.map(p=>(q%p)*p);
    const excessBefore=st.cube_columns;
    function check(h){
      st.divisors++;
      for(let j=0;j<primes.length;j++)if(!tabs[j][rows[j]+h%primes[j]])return;
      st.modular_survivors++;
      const H=BigInt(h);
      if(outer%H!==0n||H**3n>=outer)throw Error("invalid divisor");
      const n=4n*(outer/H)-H*H;
      if(n%3n!==0n)return;
      const t=iroot(n/3n,2);
      if(3n*t*t!==n||t<=H||(t-H)%2n!==0n)return;
      const x=(t-H)/2n,z=x+H;
      if(z**3n-x**3n!==outer)throw Error("pair");
      const g=gcd(Q,gcd(x,z)), nx=x/g,nz=z/g,nq=Q/g;
      st.positive_pairs++;if(g===1n)st.primitive_pairs++;
      const pair=[nx,nz,nq].join("/");st.normalized_pairs[pair]=(st.normalized_pairs[pair]||0)+1;
      const y3=x**3n+inner,y=iroot(y3,3);
      if(y**3n!==y3)return;
      const col=[nx,y/g,nz,nq].join("/");st.normalized_columns[col]=(st.normalized_columns[col]||0)+1;st.cube_columns++;
      const entries=[2n,9n,33n,15n,16n,34n].map(a=>String(a*Q));
      if(new Set(entries.concat([x,y,z].map(String))).size===9)st.new_columns++;
    }
    function visit(i,h){
      if(i===primesAndExps.length){check(h);return}
      const [p,e]=primesAndExps[i];for(let j=0;j<=e&&h<=hmax;j++,h*=p)visit(i+1,h);
    }
    visit(0,1);
    if(st.cube_columns-excessBefore<2)throw Error("missing known columns");
  }
  return st;
}

function main(wantLists=false) {
  const cap=1000000000000, order=["first","second","infinity"];
  const opt=optimize(1000000);
  if(opt.first.some(row=>Object.values(row).some(arr=>arr.length<4)))throw Error("incomplete candidate bounds");
  const C=enumerateCores(cap,opt.first);
  if(wantLists){
    const rows=["cover\tkind\tvalue"];
    C.lists.forEach((L,i)=>{for(const key of ["cores","q"])for(const n of L[key])rows.push(order[i]+"\t"+key+"\t"+n)});
    return rows.join("\n")+"\n";
  }
  const listDigests=C.lists.map(L=>Object.fromEntries(Object.entries(L).map(([k,arr])=>
    [k,sha256(arr.length?arr.join("\n")+"\n":"")])));
  const checks=C.lists.map(L=>scanAllPairs(L.q));
  const additional3Adic=C.lists.map((L,i)=>{
    const qualified=L.q.filter(q=>i===2?q%18===0:(q%9===1||q%9===8));
    return {count:qualified.length,first:qualified[0]||null};
  });
  return {cap,outer_gap:35929,inner_gap:721,slot_order:["XY","XZ","YZ","distinct"],
    max_prime_checked:C.p_limit,max_prime_per_raw_slot:C.limits,core_counts:C.summary,
    decimal_lf_list_sha256:listDigests,outer_pair_checks:checks,sharper_3_adic_subset:additional3Adic};
}

const wantLists=process.argv.includes("--lists");
const result=main(wantLists);
process.stdout.write(wantLists?result:JSON.stringify(result,null,2)+"\n");
