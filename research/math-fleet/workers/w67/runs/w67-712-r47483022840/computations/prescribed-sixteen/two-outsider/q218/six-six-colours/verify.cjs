function partialTypes(n) {
 const nedge=n*(n-1)/2, E=[],idx=Array.from({length:n},()=>Array(n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){idx[i][j]=idx[j][i]=E.length;E.push([i,j]);}
 const perms=[];function rec(p,rem){if(rem.length===0){perms.push(p.slice());return;}for(const j of rem)rec([...p,j],rem.filter(x=>x!==j));}
 rec([],Array.from({length:n},(_,i)=>i));const maps=perms.map(p=>E.map(([i,j])=>1<<idx[p[i]][p[j]]));
 const seen=new Uint8Array(1<<nedge),out=[];
 const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
 for(let g=0;g<seen.length;g++)if(!seen[g]){
  const sym=[];for(let a=0;a<perms.length;a++){const M=maps[a];let image=0;for(let b=g;b;b&=b-1)image|=M[31-Math.clz32(b&-b)];seen[image]=1;if(image===g)sym.push(perms[a]);}
  const used=new Uint8Array(1<<n);for(let N=0;N<used.length;N++)if(!used[N]){
   const stabil=[];for(const p of sym){let s=0;for(let b=N;b;b&=b-1)s|=1<<p[31-Math.clz32(b&-b)];used[s]=1;if(s===N)stabil.push(p);}
   const ends=[],done=new Set();for(let i=0;i<n;i++)if(!done.has(i)){ends.push(i);for(const p of stabil)done.add(p[i]);}
   const rows=Array(n).fill(0);for(let a=g;a;a&=a-1){let [i,j]=E[31-Math.clz32(a&-a)];rows[i]|=1<<j;rows[j]|=1<<i;}
   const b=rows.map((s,i)=>pop(s)+((N>>i)&1)),c2=x=>x*(x-1)/2;
   out.push({g,N,rows,ends,deg:b,root:pop(N),mass:pop(g)+pop(N),pairs:b.reduce((s,d)=>s+c2(d),0)});
  }
 }
 return out;
}
function checkWorst(A,B,analyze,lo=0,hi=A.length){
 const total={pairs:0,degreePass:0,graphCases:0,initialMixed:{},excluded:0,unresolved:0,example:[]};
 const c2=d=>d*(d-1)/2;
 for(let ai=lo;ai<hi;ai++){const a=A[ai];for(let bi=0;bi<B.length;bi++){
  const b=B[bi],m=a.mass+b.mass,wedges=a.pairs+b.pairs+c2(a.root+b.root);
  if(m<16||m>18)continue;total.pairs++;
  function test(i,j){const extra=i>=0?1:0,nb=m+extra,mix=10*nb-wedges-(extra?a.deg[i]+b.deg[j]:0);
   if(nb<17||mix<133)return;total.degreePass++;
   const row=Array(12).fill(0);
   for(let k=0;k<5;k++)row[k]=a.rows[k]|(((a.N>>k)&1)<<5);
   for(let k=0;k<6;k++)row[6+k]=(b.rows[k]<<6)|(((b.N>>k)&1)<<5);
   row[5]=a.N|(b.N<<6);if(extra){row[i]|=1<<(j+6);row[j+6]|=1<<i;}
   total.graphCases++;total.initialMixed[mix]=(total.initialMixed[mix]||0)+1;
   if(analyze&&analyze(row,mix-133)){total.excluded++;}else{total.unresolved++;if(total.example.length<8)total.example.push([ai,bi,i,j,mix]);}
  }
  if(m>=17)test(-1,-1);
  if(m===16)for(const i of a.ends)for(const j of b.ends)test(i,j);
 }}
 return total;
}
function packingOracle() {
 const tid=new Int16Array(4096);let id=0;
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)tid[1<<i|1<<j|1<<k]=id++;
 const Q=[];
 for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++)for(let d=c+1;d<12;d++){
  let m=1<<a|1<<b|1<<c|1<<d;Q.push([a,b,c,d,tid[m^1<<a],tid[m^1<<b],tid[m^1<<c],tid[m^1<<d]]);
 }
 const good=new Uint8Array(64);for(let s=0;s<64;s++)good[s]=[7,25,42,52].every(mask=>(s&mask)!==0&&(s&mask)!==mask)?1:0;
 const order=Q.slice();let seed=789453;for(let i=Q.length-1;i>0;i--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const j=seed%(i+1);[order[i],order[j]]=[order[j],order[i]];}
 const used=new Int32Array(220);let stamp=0;
 return function(row,budget){stamp++;let count=0;
  for(const q of order){const [a,b,c,d,t0,t1,t2,t3]=q;if(used[t0]===stamp||used[t1]===stamp||used[t2]===stamp||used[t3]===stamp)continue;
   const ix=((row[a]>>b)&1)|(((row[a]>>c)&1)<<1)|(((row[b]>>c)&1)<<2)|(((row[a]>>d)&1)<<3)|(((row[b]>>d)&1)<<4)|(((row[c]>>d)&1)<<5);
   if(!good[ix])continue;used[t0]=used[t1]=used[t2]=used[t3]=stamp;count++;if(count>budget)return true;
  }return false;
 };
}
const res=checkWorst(partialTypes(5),partialTypes(6),packingOracle());if(res.graphCases!==885148||res.unresolved)throw Error('uncovered graphs');console.log(JSON.stringify(res));